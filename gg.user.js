// ==UserScript==
// @name         Chess Analyzer V6.4.2 (Stable: Manual Respon + Auto Clock-Adaptive + Anti-Flicker)
// @namespace    https://github.com/Sumarr-ID/chess-analyzer
// @version      6.4.2
// @description  V6.4.2: Manual respon Instant/Fast/Normal/Deep (250ms/1s/3s/5s), panah stabil sekali render. Auto tetap clock-adaptive 5.9 (≤20s→50ms, 20-30s→500ms, 30-40s→1.5s, 40-60s→2.5s, >60s natural 0.6-8s). Gerakan auto selalu pakai langkah terakhir hasil analisa. MultiPV atomic, Opening Repertoire, Human-Like Survival, Dynamic ELO, Opponent AI. Gunakan hanya di analysis board/bot/lingkungan yang mengizinkan.
// @author       Sumarr-ID
// @license      GPL-3.0-or-later
// @match        *://*/*
// @run-at       document-idle
// @grant        GM_xmlhttpRequest
// @grant        GM_getValue
// @grant        GM_setValue
// @connect      unpkg.com
// @connect      cdn.jsdelivr.net
// ==/UserScript==

(function () {
    'use strict';

    if (window.__chessAnalyzerV642Loaded) return;
    window.__chessAnalyzerV642Loaded = true;

    // =========================================================================
    // 0. GM_* WRAPPER
    // =========================================================================
    const _gmGet = (k, d) => {
        try { if (typeof GM_getValue === 'function') return GM_getValue(k, d); } catch (e) {}
        try {
            const v = localStorage.getItem('ch_' + k);
            return v === null ? d : JSON.parse(v);
        } catch (e) { return d; }
    };
    const _gmSet = (k, v) => {
        try { if (typeof GM_setValue === 'function') { GM_setValue(k, v); return; } } catch (e) {}
        try { localStorage.setItem('ch_' + k, JSON.stringify(v)); } catch (e) {}
    };

    function gmFetch(url, type) {
        return new Promise((resolve, reject) => {
            try {
                if (typeof GM_xmlhttpRequest === 'function') {
                    GM_xmlhttpRequest({
                        method: 'GET',
                        url: url,
                        responseType: type === 'text' ? 'text' : 'arraybuffer',
                        timeout: 120000,
                        onload: (r) => {
                            if (r.status >= 200 && r.status < 300 && r.response) resolve(r.response);
                            else reject(new Error('HTTP ' + r.status));
                        },
                        onerror: () => reject(new Error('network error')),
                        ontimeout: () => reject(new Error('timeout'))
                    });
                    return;
                }
            } catch (e) {}
            fetch(url, { mode: 'cors', credentials: 'omit' })
                .then(r => r.ok ? (type === 'text' ? r.text() : r.arrayBuffer()) : Promise.reject(new Error('HTTP ' + r.status)))
                .then(resolve, reject);
        });
    }

    // =========================================================================
    // 1. KONSTANTA & UTILITAS PAPAN
    // =========================================================================
    const FILES = 'abcdefgh';
    const START_BOARD = 'rnbqkbnrpppppppp................................PPPPPPPPRNBQKBNR'.split('');
    const PIECE_VALUE = { p: 1, n: 3, b: 3, r: 5, q: 9, k: 100 };
    const MATE_SCORE = 30000;
    const DEPTH_CAP = 20;
    const QUICK_ONLY_THRESHOLD_MS = 1500;
    const CLICK_OVERHEAD_MS = 100;
    const AUTO_OV_UPDATE_INTERVAL_MS = 500;

    // Manual respon — sama seperti 5.9 tapi dalam ms
    const THINK_NAMES = ['Instant', 'Fast', 'Normal', 'Deep'];
    const THINK_MS    = [250, 1000, 3000, 5000];

    const idx = (f, r) => (7 - r) * 8 + f;
    const fileOf = (i) => i % 8;
    const rankOf = (i) => 7 - Math.floor(i / 8);
    const sqName = (i) => FILES[fileOf(i)] + (rankOf(i) + 1);
    const sqFromName = (s) => idx(FILES.indexOf(s[0]), Number(s[1]) - 1);
    const colorOf = (ch) => (ch === '.' ? null : (ch === ch.toUpperCase() ? 'w' : 'b'));
    const other = (c) => (c === 'w' ? 'b' : 'w');
    const sameBoard = (a, b) => !!a && !!b && a.length === b.length && a.every((v, i) => v === b[i]);

    function parseUci(m) {
        if (!m || m.length < 4 || m === '(none)' || m === '0000') return null;
        return { from: sqFromName(m.slice(0, 2)), to: sqFromName(m.slice(2, 4)), promo: m[4] || '' };
    }

    function applyUci(board, uci) {
        const mv = parseUci(uci);
        if (!mv) return board.slice();
        const b = board.slice();
        const pc = b[mv.from];
        const isPawn = pc === 'P' || pc === 'p', isKing = pc === 'K' || pc === 'k';
        if (isPawn && fileOf(mv.from) !== fileOf(mv.to) && b[mv.to] === '.') b[idx(fileOf(mv.to), rankOf(mv.from))] = '.';
        if (isKing && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) {
            const rank = rankOf(mv.from), kingSide = fileOf(mv.to) > fileOf(mv.from);
            b[idx(kingSide ? 5 : 3, rank)] = b[idx(kingSide ? 7 : 0, rank)];
            b[idx(kingSide ? 7 : 0, rank)] = '.';
        }
        b[mv.to] = mv.promo ? (colorOf(pc) === 'w' ? mv.promo.toUpperCase() : mv.promo.toLowerCase()) : pc;
        b[mv.from] = '.';
        return b;
    }

    function boardToFen(board, turn, rights, ep) {
        const rows = [];
        for (let r = 0; r < 8; r++) {
            let s = '', empty = 0;
            for (let f = 0; f < 8; f++) {
                const ch = board[r * 8 + f];
                if (ch === '.') { empty++; }
                else { if (empty) s += empty; empty = 0; s += ch; }
            }
            if (empty) s += empty;
            rows.push(s);
        }
        return rows.join('/') + ' ' + turn + ' ' + (rights || '-') + ' ' + (ep || '-') + ' 0 1';
    }

    function kingAttacked(board, color) {
        const king = color === 'w' ? 'K' : 'k';
        const k = board.indexOf(king);
        if (k < 0) return false;
        const kf = fileOf(k), kr = rankOf(k);
        const enemy = (ch, set) => ch !== '.' && colorOf(ch) !== color && set.indexOf(ch.toLowerCase()) >= 0;
        const pr = color === 'w' ? kr + 1 : kr - 1;
        for (const df of [-1, 1]) {
            const f = kf + df;
            if (f >= 0 && f < 8 && pr >= 0 && pr < 8 && enemy(board[idx(f, pr)], 'p')) return true;
        }
        for (const [df, dr] of [[1,2],[2,1],[-1,2],[-2,1],[1,-2],[2,-1],[-1,-2],[-2,-1]]) {
            const f = kf + df, r = kr + dr;
            if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'n')) return true;
        }
        for (let df = -1; df <= 1; df++) for (let dr = -1; dr <= 1; dr++) {
            if (!df && !dr) continue;
            const f = kf + df, r = kr + dr;
            if (f >= 0 && f < 8 && r >= 0 && r < 8 && enemy(board[idx(f, r)], 'k')) return true;
        }
        const rays = [[1,0,'rq'],[-1,0,'rq'],[0,1,'rq'],[0,-1,'rq'],[1,1,'bq'],[1,-1,'bq'],[-1,1,'bq'],[-1,-1,'bq']];
        for (const [df, dr, set] of rays) {
            let f = kf + df, r = kr + dr;
            while (f >= 0 && f < 8 && r >= 0 && r < 8) {
                const ch = board[idx(f, r)];
                if (ch !== '.') { if (enemy(ch, set)) return true; break; }
                f += df; r += dr;
            }
        }
        return false;
    }

    function attacksSquare(board, from, to) {
        if (from === to || from < 0 || from > 63 || to < 0 || to > 63) return false;
        const pc = board[from];
        if (!pc || pc === '.') return false;
        const kind = pc.toLowerCase(), color = colorOf(pc);
        const ff = fileOf(from), fr = rankOf(from), tf = fileOf(to), tr = rankOf(to);
        const df = tf - ff, dr = tr - fr;
        if (kind === 'p') return tr === fr + (color === 'w' ? 1 : -1) && Math.abs(df) === 1;
        if (kind === 'n') return (Math.abs(df) === 1 && Math.abs(dr) === 2) || (Math.abs(df) === 2 && Math.abs(dr) === 1);
        if (kind === 'k') return Math.max(Math.abs(df), Math.abs(dr)) === 1;
        const slide = (sf, sr) => {
            let f = ff + sf, r = fr + sr;
            while (f >= 0 && f < 8 && r >= 0 && r < 8) {
                if (f === tf && r === tr) return true;
                if (board[idx(f, r)] !== '.') return false;
                f += sf; r += sr;
            }
            return false;
        };
        if ((kind === 'b' || kind === 'q') && Math.abs(df) === Math.abs(dr) && df !== 0) return slide(Math.sign(df), Math.sign(dr));
        if ((kind === 'r' || kind === 'q') && ((df === 0) !== (dr === 0))) return slide(Math.sign(df), Math.sign(dr));
        return false;
    }

    function attackersOf(board, sq, color) {
        const out = [];
        for (let i = 0; i < 64; i++) {
            const ch = board[i];
            if (ch !== '.' && colorOf(ch) === color && attacksSquare(board, i, sq)) out.push(i);
        }
        return out;
    }

    function materialOf(board, color) {
        let m = 0;
        for (const c of board) if (c !== '.' && colorOf(c) === color) m += PIECE_VALUE[c.toLowerCase()] || 0;
        return m;
    }

    function boardIsSane(board) {
        let wk = 0, bk = 0, n = 0;
        for (const ch of board) {
            if (ch === 'K') wk++;
            else if (ch === 'k') bk++;
            if (ch !== '.') n++;
        }
        if (wk !== 1 || bk !== 1 || n > 32) return false;
        for (let f = 0; f < 8; f++) {
            for (const r of [0, 7]) {
                const ch = board[idx(f, r)];
                if (ch === 'P' || ch === 'p') return false;
            }
        }
        return true;
    }

    // =========================================================================
    // 2. SKOR, WIN%, AKURASI
    // =========================================================================
    function lineScore(l) {
        if (l.mate !== null && l.mate !== undefined) return l.mate > 0 ? MATE_SCORE - l.mate : -MATE_SCORE + Math.abs(l.mate);
        return l.cp === null || l.cp === undefined ? 0 : l.cp;
    }

    function winPct(cp) {
        const c = Math.max(-1000, Math.min(1000, cp));
        return 50 + 50 * (2 / (1 + Math.exp(-0.00368208 * c)) - 1);
    }

    function moveAccuracy(winLoss) {
        const a = 103.1668 * Math.exp(-0.04354 * Math.max(0, winLoss)) - 3.1669;
        return Math.max(0, Math.min(100, a));
    }

    // =========================================================================
    // 3. OPENING REPERTOIRE
    // =========================================================================
    const REPERTOIRE_DATA = [
        ["w", "Italian Game", "e2e4 e7e5 g1f3 b8c6 f1c4"],
        ["w", "Ruy Lopez", "e2e4 e7e5 g1f3 b8c6 f1b5"],
        ["w", "London System", "d2d4 d7d5 c1f4"],
        ["w", "Catalan", "d2d4 g8f6 c2c4 e7e6 g2g3"],
        ["b", "Sicilian Defense", "e2e4 c7c5"],
        ["b", "French Defense", "e2e4 e7e6"],
        ["b", "Caro-Kann", "e2e4 c7c6"],
        ["b", "King's Indian", "d2d4 g8f6 c2c4 g7g6"],
    ];

    const gambits = (() => {
        let built = null;
        const KEY = (board, turn) => board.join('') + turn;

        function parseMoves(moves) {
            const out = [];
            for (const tok of String(moves || '').split(' ')) {
                if (!tok) continue;
                out.push({ uci: tok });
            }
            return out;
        }

        function addLine(st, side, name, moves) {
            st.lines++;
            const toks = parseMoves(moves);
            const li = st.parsed.length;
            let board = START_BOARD.slice(), turn = 'w';
            for (let i = 0; i < toks.length; i++) {
                const tk = toks[i];
                const k = KEY(board, turn);
                st.posSet.add(k);
                if (!st.nameAt.has(k)) st.nameAt.set(k, name);
                let lst = st.pass.get(k);
                if (!lst) st.pass.set(k, lst = []);
                lst.push({ line: li, at: i });
                board = applyUci(board, tk.uci);
                turn = other(turn);
            }
            const end = KEY(board, turn);
            st.posSet.add(end);
            if (!st.nameAt.has(end)) st.nameAt.set(end, name);
            st.parsed.push({ side, name, toks });
        }

        function build() {
            const st = { posSet: new Set(), nameAt: new Map(), pass: new Map(), parsed: [], lines: 0 };
            for (const [side, name, moves] of REPERTOIRE_DATA) addLine(st, side, name, moves);
            built = st;
        }

        const ensure = () => { if (!built) build(); };

        return {
            candidates(board, turn, mode, pick) {
                if (!mode) return [];
                ensure();
                let arr = [];
                const k = KEY(board, turn);
                const passes = built.pass.get(k);
                if (passes) {
                    for (const p of passes) {
                        const line = built.parsed[p.line];
                        if (!line) continue;
                        if (pick && line.name !== pick) continue;
                        const tk = line.toks[p.at];
                        if (tk) arr.push({ move: tk.uci, name: line.name, kind: 't' });
                    }
                }
                return arr;
            },
            names() {
                ensure();
                const seen = new Set(), out = [];
                for (const [side, name] of REPERTOIRE_DATA) {
                    if (seen.has(name)) continue;
                    seen.add(name);
                    out.push({ name, side });
                }
                return out.sort((a, b) => a.name.localeCompare(b.name));
            },
            openingName(board, turn) {
                ensure();
                return built.nameAt.get(KEY(board, turn)) || '';
            },
            isBook(board, turn) {
                ensure();
                return built.posSet.has(KEY(board, turn));
            }
        };
    })();

    // =========================================================================
    // 4. HUMAN-LIKE SURVIVAL
    // =========================================================================
    const Rng = {
        gauss(rnd) {
            let u = 0, v = 0;
            while (u === 0) u = rnd();
            while (v === 0) v = rnd();
            return Math.sqrt(-2.0 * Math.log(u)) * Math.cos(2.0 * Math.PI * v);
        }
    };
    const ACC = { TARGET: 62.5, LOW: 50, HIGH: 75, DEFAULT_ELO: 1500, ELO_MIN: 100, ELO_MAX: 3000, ELO_FULL: 2700 };

    function clampElo(e) { return Math.max(ACC.ELO_MIN, Math.min(ACC.ELO_MAX, e)); }
    function humanEloFor(me, opp) {
        const m = Number(me) >= ACC.ELO_MIN ? clampElo(Number(me)) : 0;
        const o = Number(opp) >= ACC.ELO_MIN ? clampElo(Number(opp)) : 0;
        if (o > 0 && (m === 0 || o > m)) return clampElo(Math.max(m, o - 50));
        return m || ACC.DEFAULT_ELO;
    }
    function sigmaOf(elo) {
        if (elo >= ACC.ELO_FULL) return 0;
        return 12 + 380 * Math.exp(-(elo - 400) / 520.0);
    }
    function safeLimits(elo, bestWin, bestCp) {
        const k = elo <= 1000 ? 1.0 : elo >= 2400 ? 0.7 : 1.0 - 0.3 * (elo - 1000) / 1400;
        let cap, floor;
        if (bestWin >= 75) { cap = 12; floor = 58; }
        else if (bestWin >= 65) { cap = 9; floor = 55; }
        else if (bestWin >= 55) { cap = 5; floor = 0; }
        else if (bestWin >= 50) { cap = 2.5; floor = 0; }
        else if (bestWin >= 43) { cap = 1.5; floor = 0; }
        else { cap = 0.75; floor = 0; }
        return { cap: Math.max(0.5, Math.min(cap * k, 12)), floor, cp: bestCp > 300 ? 220 : 120 };
    }
    function blurOf(elo) {
        return Math.max(0.5, sigmaOf(Math.min(elo, ACC.ELO_FULL)) / 22.0);
    }

    function naturalness(board, uci, opts = {}) {
        let p = 1.0;
        try {
            const mv = parseUci(uci);
            if (!mv) return p;
            const pc = board[mv.from];
            const isPawn = pc === 'P' || pc === 'p';
            if (board[mv.to] !== '.' || (isPawn && fileOf(mv.from) !== fileOf(mv.to))) p *= 1.35;
            if ((pc === 'K' || pc === 'k') && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) p *= 1.2;
            if (mv.promo) p *= 1.3;
            if (kingAttacked(applyUci(board, uci), other(colorOf(pc)))) p *= 1.25;
            if (opts.defensive) {
                const after = applyUci(board, uci);
                const beforeMat = materialOf(board, 'w') + materialOf(board, 'b');
                const afterMat = materialOf(after, 'w') + materialOf(after, 'b');
                if (afterMat < beforeMat) p *= 1.15;
                if ((pc === 'K' || pc === 'k') && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2) p *= 1.25;
            }
            if (opts.offensive) {
                if (kingAttacked(applyUci(board, uci), other(colorOf(pc)))) p *= 1.3;
                const to = mv.to;
                for (let i = 0; i < 64; i++) {
                    const c = board[i];
                    if (c !== '.' && colorOf(c) === other(colorOf(pc)) && attacksSquare(applyUci(board, uci), to, i)) {
                        p *= 1.1; break;
                    }
                }
            }
        } catch (e) {}
        return p;
    }

    function expectedAcc(ok, seen, prior, acc, beta) {
        let s = 0, a = 0;
        for (let i = 0; i < ok.length; i++) {
            if (!ok[i]) continue;
            const w = prior[i] * Math.exp(-seen[i] * beta);
            s += w; a += w * acc[i];
        }
        return s <= 0 ? 100 : a / s;
    }

    class Meter {
        reset() {
            this.sum = 0; this.n = 0; this.last = 100;
            this.target = ACC.LOW + 2 + Math.random() * 6;
        }
        constructor() { this.reset(); }
        add(a) { this.sum += a; this.last = a; this.n++; }
        mean() { return this.n === 0 ? this.target : this.sum / this.n; }
    }

    function humanPick(board, cands, elo, meter, rnd, opts = {}) {
        const n = cands.length;
        if (n <= 1) return { index: 0, accuracy: 100, mode: 'forced' };
        const e = elo <= 0 ? ACC.DEFAULT_ELO : clampElo(elo);
        const sc = cands.map(lineScore);
        if (sc[0] >= MATE_SCORE - 1) return { index: 0, accuracy: 100, mode: 'mate' };

        const best = winPct(sc[0]);
        const loss = [], acc = [], seen = [], prior = [], ok = [];
        const bl = Math.min(4, blurOf(e));
        const safe = safeLimits(e, best, sc[0]);
        let mode = 'natural';

        if (meter.last < 55) safe.cap = Math.min(safe.cap, 1.5);

        if (best < 50) {
            safe.cap = Math.min(safe.cap, best < 43 ? 0.75 : 1.25);
            mode = 'survival';
        } else if (best <= 54) {
            safe.cap = Math.min(safe.cap, 2.0);
            mode = 'draw-aware';
        }

        if (best >= 65) {
            safe.cap = Math.min(safe.cap, best >= 80 ? 8 : 6);
            safe.floor = Math.max(safe.floor, 52);
            mode = 'protecting-win';
        }

        let okCount = 0;
        for (let i = 0; i < n; i++) {
            loss[i] = Math.max(0, best - winPct(sc[i]));
            acc[i] = moveAccuracy(loss[i]);
            const mateLosing = sc[i] <= -MATE_SCORE + 200;
            ok[i] = i === 0 || (!mateLosing && loss[i] <= safe.cap && winPct(sc[i]) >= safe.floor && sc[0] - sc[i] <= safe.cp);
            if (ok[i]) okCount++;
            const dangerScale = best < 50 ? 0.25 : best < 55 ? 0.45 : best >= 65 ? 0.8 : 1;
            seen[i] = Math.max(0, loss[i] + Rng.gauss(rnd) * bl * dangerScale);
            prior[i] = naturalness(board, cands[i].move, {
                defensive: !!opts.defensive || best < 55,
                offensive: !!opts.offensive && best >= 50
            }) * (opts.boost ? opts.boost(cands[i].move) : 1);
        }

        if (best < 50 || okCount < 2) return { index: 0, accuracy: acc[0], mode: best < 50 ? 'survival' : mode };

        const gain = Math.min(5.0, 0.12 * meter.n);
        const tgt = Math.max(ACC.LOW, Math.min(ACC.HIGH, meter.target || ACC.TARGET));
        let steer = tgt + gain * (tgt - meter.mean());
        steer = Math.max(ACC.LOW, Math.min(ACC.HIGH, steer));
        const BMIN = -0.8, BMAX = 4;
        let beta;
        if (steer >= expectedAcc(ok, seen, prior, acc, BMAX)) beta = BMAX;
        else if (steer <= expectedAcc(ok, seen, prior, acc, BMIN)) beta = BMIN;
        else {
            let lo = BMIN, hi = BMAX;
            for (let k = 0; k < 40; k++) {
                const mid = (lo + hi) / 2;
                if (expectedAcc(ok, seen, prior, acc, mid) < steer) lo = mid;
                else hi = mid;
            }
            beta = (lo + hi) / 2;
        }
        let total = 0;
        const w = [];
        for (let i = 0; i < n; i++) {
            w[i] = ok[i] ? prior[i] * Math.exp(-seen[i] * beta) : 0;
            total += w[i];
        }
        let pick = 0;
        if (total > 0) {
            let x = rnd() * total;
            for (let i = 0; i < n; i++) {
                x -= w[i];
                if (x <= 0 && w[i] > 0) { pick = i; break; }
            }
        }
        if (!ok[pick] || (pick !== 0 && loss[pick] > safe.cap)) pick = 0;
        return { index: pick, accuracy: acc[pick], mode };
    }

    // =========================================================================
    // 5. AI PROFIL LAWAN
    // =========================================================================
    const OPP_KEY = 'cc_opp_memory_v60';
    let oppMemory = {};
    try { oppMemory = _gmGet(OPP_KEY, {}) || {}; } catch (e) { oppMemory = {}; }

    function saveOppMemory() {
        try { _gmSet(OPP_KEY, oppMemory); } catch (e) {}
    }

    function summarizeOpponent(plies, oppName) {
        const list = (plies || []).filter(Boolean);
        const scored = list.filter(p => p.scored && Number.isFinite(p.loss));
        const bad = scored.filter(p => p.cls === 'blunder' || p.cls === 'mistake' || p.cls === 'miss' || p.loss >= 10).length;
        const rate = scored.length ? Math.round(100 * bad / scored.length) : 0;
        const n = list.length;
        const count = key => list.filter(p => p[key]).length;
        const pct = key => n ? count(key) / n : 0;
        const captureRate = pct('capture'), checkRate = pct('check');
        const castleRate = pct('castle'), pawnRate = pct('pawnMove');
        const centralRate = pct('centralMove');
        let style = 'balanced';
        if (captureRate + checkRate > 0.62) style = 'aggressive';
        else if (castleRate > 0.15 && captureRate < 0.25 && centralRate > 0.25) style = 'positional';
        else if (checkRate > 0.18 || captureRate > 0.38) style = 'tactical';
        else if (pawnRate > 0.62 && checkRate < 0.10) style = 'solid';
        const saved = oppName ? oppMemory[oppName] : null;
        if (saved && n < 3 && saved.style) {
            style = saved.style === 'traps' ? 'aggressive' : saved.style;
        }
        return {
            moves: n, scoredMoves: scored.length, blunders: bad, blunderRate: rate,
            captures: count('capture'), checks: count('check'), castles: count('castle'),
            pawnMoves: count('pawnMove'), centralMoves: count('centralMove'), style,
            savedGames: saved ? saved.games : 0,
            text: (oppName ? oppName + ': ' : 'Lawan: ') + n + ' langkah · gaya ' + style +
                ' · tangkap ' + Math.round(captureRate * 100) + '% · skak ' + Math.round(checkRate * 100) + '%'
        };
    }

    function commitOpponentGame(oppName) {
        if (!oppName || oppPlies.length < 3) return;
        const old = oppMemory[oppName] || {};
        const add = key => oppPlies.filter(p => p[key]).length;
        const scored = oppPlies.filter(p => p.scored && Number.isFinite(p.loss));
        const bad = scored.filter(p => p.cls === 'blunder' || p.cls === 'mistake' || p.cls === 'miss' || p.loss >= 10).length;
        const next = {
            games: (old.games || 0) + 1,
            totalMoves: (old.totalMoves || 0) + oppPlies.length,
            totalScored: (old.totalScored || 0) + scored.length,
            totalBad: (old.totalBad || 0) + bad,
            captures: (old.captures || 0) + add('capture'),
            checks: (old.checks || 0) + add('check'),
            castles: (old.castles || 0) + add('castle'),
            pawnMoves: (old.pawnMoves || 0) + add('pawnMove'),
            centralMoves: (old.centralMoves || 0) + add('centralMove')
        };
        next.blunderRate = next.totalScored ? Math.round(100 * next.totalBad / next.totalScored) : 0;
        const total = Math.max(1, next.totalMoves);
        const captureRate = next.captures / total, checkRate = next.checks / total;
        const castleRate = next.castles / total, centralRate = next.centralMoves / total;
        next.style = captureRate + checkRate > 0.62 ? 'aggressive' :
            (castleRate > 0.15 && captureRate < 0.25 && centralRate > 0.25 ? 'positional' :
            (checkRate > 0.18 || captureRate > 0.38 ? 'tactical' :
            (next.pawnMoves / total > 0.62 && checkRate < 0.10 ? 'solid' : 'balanced')));
        oppMemory[oppName] = next;
        saveOppMemory();
    }

    function resetOpponentSession() {
        oppPlies.length = 0;
        oppTimes.length = 0;
        lastOppMoveAt = 0;
    }

    // =========================================================================
    // 6. ADAPTER PAPAN + READ CLOCK
    // =========================================================================
    function isVisible(r) { return r.width >= 120 && r.height >= 120 && r.bottom > 0 && r.right > 0; }

    function readPlayerRating(side) {
        const roots = side === 'top'
            ? ['.player-top', '.ruser-top', '[class*="player-top"]']
            : ['.player-bottom', '.ruser-bottom', '[class*="player-bottom"]'];
        const seen = new Set();
        for (const sel of roots) {
            for (const root of document.querySelectorAll(sel)) {
                if (seen.has(root)) continue;
                seen.add(root);
                const dataNodes = root.querySelectorAll('[data-rating]');
                for (const el of dataNodes) {
                    const value = Number(el.getAttribute('data-rating'));
                    if (value >= 100 && value <= 3000) return value;
                }
                const nodes = [root, ...root.querySelectorAll('[class~="rating"], [class*="rating"]')];
                for (const el of nodes) {
                    const raw = (el.textContent || '').replace(/,/g, ' ').trim();
                    const matches = raw.match(/(?:^|\s)([0-9]{3,4})(?=\s|$|\()/g) || [];
                    for (const token of matches) {
                        const value = Number(token.replace(/\D/g, ''));
                        if (value >= 100 && value <= 3000) return value;
                    }
                }
            }
        }
        return null;
    }

    function readClock(rd) {
        try {
            const boardRect = rd.rect;
            const selectors = [
                '.clock-component.clock-player-turn',
                '.clock-component',
                '.clock',
                '[class*="clock" i]',
                '[class*="timer" i]',
                'time'
            ];
            let bestClock = null;
            let bestDist = Infinity;

            for (const sel of selectors) {
                let els;
                try { els = document.querySelectorAll(sel); } catch (e) { continue; }
                for (const el of els) {
                    const rect = el.getBoundingClientRect();
                    if (rect.width < 20 || rect.height < 10) continue;
                    if (rect.bottom < 0 || rect.right < 0) continue;

                    const distTop = Math.abs(rect.bottom - boardRect.top);
                    const distBottom = Math.abs(rect.top - boardRect.bottom);
                    const dist = Math.min(distTop, distBottom);
                    if (dist > 260) continue;

                    const text = (el.textContent || '').replace(/\s+/g, ' ').trim();
                    if (!text || text.length > 20) continue;

                    let m = /^(\d{1,2}):(\d{2})$/.exec(text);
                    if (m) {
                        const totalSec = parseInt(m[1], 10) * 60 + parseInt(m[2], 10);
                        if (dist < bestDist) { bestDist = dist; bestClock = totalSec; }
                        continue;
                    }
                    m = /^(\d{1,2}):(\d{2})\.(\d)$/.exec(text);
                    if (m) {
                        const totalSec = parseInt(m[1], 10) * 60 + parseInt(m[2], 10) + parseInt(m[3], 10) / 10;
                        if (dist < bestDist) { bestDist = dist; bestClock = totalSec; }
                        continue;
                    }
                    m = /^(\d{1,2})\.(\d)$/.exec(text);
                    if (m) {
                        const totalSec = parseInt(m[1], 10) + parseInt(m[2], 10) / 10;
                        if (dist < bestDist) { bestDist = dist; bestClock = totalSec; }
                        continue;
                    }
                }
            }
            return bestClock;
        } catch (e) {
            return null;
        }
    }

    function readChessCom() {
        const el = document.querySelector('wc-chess-board, chess-board');
        if (!el) return null;
        const rect = el.getBoundingClientRect();
        if (!isVisible(rect)) return null;
        const flipped = el.classList.contains('flipped');
        const board = new Array(64).fill('.');
        const cw = rect.width / 8, ch = rect.height / 8;
        let count = 0;
        for (const p of el.querySelectorAll('.piece')) {
            let code = null, sq = null;
            for (const c of p.classList) {
                if (/^[wb][pnbrqk]$/.test(c)) code = c;
                else {
                    const m = /^square-([1-8])([1-8])$/.exec(c);
                    if (m) sq = [Number(m[1]) - 1, Number(m[2]) - 1];
                }
            }
            const ds = p.getAttribute('data-square') || p.getAttribute('data-sq');
            if (!sq && ds && /^[a-h][1-8]$/.test(ds)) sq = [FILES.indexOf(ds[0]), Number(ds[1]) - 1];
            if (!code) {
                const dp = p.getAttribute('data-piece');
                if (dp && /^[wb][pnbrqk]$/i.test(dp)) code = dp.toLowerCase();
            }
            if (!sq && cw > 0 && ch > 0) {
                const r = p.getBoundingClientRect();
                const col = Math.floor((r.left + r.width / 2 - rect.left) / cw);
                const row = Math.floor((r.top + r.height / 2 - rect.top) / ch);
                if (col >= 0 && col < 8 && row >= 0 && row < 8) sq = [flipped ? 7 - col : col, flipped ? 7 - row : row];
            }
            if (!code || !sq) continue;
            board[idx(sq[0], sq[1])] = code[0] === 'w' ? code[1].toUpperCase() : code[1];
            count++;
        }
        if (count < 2) return null;
        const last = [];
        for (const h of el.querySelectorAll('.highlight')) {
            for (const c of h.classList) {
                const m = /^square-([1-8])([1-8])$/.exec(c);
                if (m) last.push(idx(Number(m[1]) - 1, Number(m[2]) - 1));
            }
        }
        let oppName = null;
        try {
            const top = document.querySelector('.player-top .user-username-component, .player-top .user-tagline-username, [class*="player-top"] [class*="username"]');
            if (top && top.textContent) oppName = top.textContent.trim().slice(0, 30);
        } catch (e) {}
        return {
            board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el, rect, kind: 'chess.com', oppName,
            oppRating: readPlayerRating(flipped ? 'bottom' : 'top'),
            myRating: readPlayerRating(flipped ? 'top' : 'bottom')
        };
    }

    function readLichess() {
        let cb = document.querySelector('.main-board cg-board') || document.querySelector('cg-board');
        if (!cb) return null;
        const rect = cb.getBoundingClientRect();
        if (!isVisible(rect)) return null;
        const wrap = cb.closest('.cg-wrap');
        const flipped = !!(wrap && wrap.classList.contains('orientation-black'));
        const cw = rect.width / 8, ch = rect.height / 8;
        const toIdx = (el) => {
            const r = el.getBoundingClientRect();
            const c = Math.floor((r.left + r.width / 2 - rect.left) / cw);
            const rw = Math.floor((r.top + r.height / 2 - rect.top) / ch);
            if (c < 0 || c > 7 || rw < 0 || rw > 7) return -1;
            return flipped ? (7 - rw) * 8 + (7 - c) : rw * 8 + c;
        };
        const board = new Array(64).fill('.');
        const roles = { pawn: 'p', knight: 'n', bishop: 'b', rook: 'r', queen: 'q', king: 'k' };
        let count = 0;
        for (const p of cb.querySelectorAll('piece')) {
            const cl = p.classList;
            if (cl.contains('ghost') || cl.contains('dragging')) return null;
            if (cl.contains('fading')) continue;
            const white = cl.contains('white'), black = cl.contains('black');
            let role = null;
            for (const c of cl) if (roles[c]) role = roles[c];
            if (!role || white === black) continue;
            const i = toIdx(p);
            if (i < 0) continue;
            board[i] = white ? role.toUpperCase() : role;
            count++;
        }
        if (count < 2) return null;
        const last = [];
        for (const s of cb.querySelectorAll('square.last-move')) {
            const i = toIdx(s);
            if (i >= 0) last.push(i);
        }
        let oppName = null;
        try {
            const top = document.querySelector('.ruser-top .user-link, .player-top .user-link');
            if (top && top.textContent) oppName = top.textContent.trim().slice(0, 30);
        } catch (e) {}
        return {
            board, last: last.length === 2 ? last : [], bottom: flipped ? 'b' : 'w', flipped, el: cb, rect, kind: 'lichess', oppName,
            oppRating: readPlayerRating(flipped ? 'bottom' : 'top'),
            myRating: readPlayerRating(flipped ? 'top' : 'bottom')
        };
    }

    function readBoard() {
        try { return readChessCom() || readLichess(); } catch (e) { return null; }
    }

    // =========================================================================
    // 7. TRACKER POSISI — 3-tier status
    // =========================================================================
    class PositionTracker {
        reset() {
            this.prev = null;
            this.turn = null;
            this.turnStatus = 'unknown';
            this.lost = { K: false, Q: false, k: false, q: false };
            this.ep = '-';
        }
        constructor() { this.reset(); }
        observe(board, last, bottom) {
            if (!boardIsSane(board)) return null;
            const atStart = sameBoard(board, START_BOARD);
            if (atStart) {
                this.reset();
                this.turn = 'w';
                this.turnStatus = 'confirmed';
            } else if (this.prev && !sameBoard(this.prev, board)) {
                let w = false, b = false;
                for (let i = 0; i < 64; i++) {
                    if (board[i] !== '.' && board[i] !== this.prev[i]) {
                        if (colorOf(board[i]) === 'w') w = true; else b = true;
                    }
                }
                const mover = w === b ? null : (w ? 'w' : 'b');
                if (mover) {
                    this.turn = other(mover);
                    this.turnStatus = 'confirmed';
                }
                let changed = 0;
                for (let i = 0; i < 64; i++) if (board[i] !== this.prev[i]) changed++;
                if (changed > 4) this.lost = { K: false, Q: false, k: false, q: false };
            }
            if (last && last.length === 2) {
                const occ = last.filter(i => board[i] !== '.');
                if (occ.length === 1) {
                    this.turn = other(colorOf(board[occ[0]]));
                    this.turnStatus = 'confirmed';
                }
            }
            if (!this.turn) {
                this.turn = bottom || 'w';
                this.turnStatus = 'inferred';
            }
            if (kingAttacked(board, other(this.turn))) {
                if (kingAttacked(board, this.turn)) return null;
                this.turn = other(this.turn);
                if (this.turnStatus === 'confirmed') this.turnStatus = 'inferred';
            }
            const need = { K: [60, 'K', 63, 'R'], Q: [60, 'K', 56, 'R'], k: [4, 'k', 7, 'r'], q: [4, 'k', 0, 'r'] };
            let rights = '';
            for (const key of ['K', 'Q', 'k', 'q']) {
                const [ki, kc, ri, rc] = need[key];
                if (board[ki] !== kc || board[ri] !== rc) this.lost[key] = true;
                if (!this.lost[key]) rights += key;
            }
            this.ep = '-';
            if (last && last.length === 2) {
                for (const [a, b] of [[last[0], last[1]], [last[1], last[0]]]) {
                    const pc = board[b];
                    if ((pc === 'P' || pc === 'p') && fileOf(a) === fileOf(b) && Math.abs(rankOf(a) - rankOf(b)) === 2 && board[a] === '.') {
                        const mid = idx(fileOf(a), (rankOf(a) + rankOf(b)) / 2);
                        if ((pc === 'P') === (this.turn === 'b')) this.ep = sqName(mid);
                    }
                }
            }
            this.prev = board.slice();
            return {
                fen: boardToFen(board, this.turn, rights, this.ep),
                turn: this.turn,
                turnStatus: this.turnStatus,
                turnGuessed: this.turnStatus === 'unknown'
            };
        }
    }

    function inferMove(prev, cur) {
        let w = false, b = false;
        for (let i = 0; i < 64; i++) {
            if (cur[i] !== '.' && cur[i] !== prev[i]) {
                if (colorOf(cur[i]) === 'w') w = true; else b = true;
            }
        }
        const mover = w === b ? null : (w ? 'w' : 'b');
        if (!mover) return null;
        const froms = [], tos = [];
        for (let i = 0; i < 64; i++) {
            if (prev[i] !== '.' && colorOf(prev[i]) === mover && prev[i] !== cur[i]) froms.push(i);
            if (cur[i] !== '.' && colorOf(cur[i]) === mover && cur[i] !== prev[i]) tos.push(i);
        }
        for (const f of froms) {
            for (const t of tos) {
                if (f === t) continue;
                const pc = prev[f];
                let promo = '';
                if ((pc === 'P' || pc === 'p') && (rankOf(t) === 7 || rankOf(t) === 0) && cur[t].toLowerCase() !== 'p') promo = cur[t].toLowerCase();
                const uci = sqName(f) + sqName(t) + promo;
                if (sameBoard(applyUci(prev, uci), cur)) return uci;
            }
        }
        return null;
    }

    // =========================================================================
    // 8. ENGINE STOCKFISH 19 WASM — FIXED MultiPV Atomic
    // =========================================================================
    const SF_URLS = [
        ['https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm'],
        ['https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm']
    ];

    async function bootStockfish(onStatus) {
        const cacheKey = 'sf19_cache_v60';
        let jsText = null, wasmBuf = null;
        try {
            const cached = _gmGet(cacheKey, null);
            if (cached && cached.js && cached.wasm) {
                jsText = cached.js;
                const bin = atob(cached.wasm);
                wasmBuf = new Uint8Array(bin.length);
                for (let i = 0; i < bin.length; i++) wasmBuf[i] = bin.charCodeAt(i);
            }
        } catch (e) {}

        if (!jsText || !wasmBuf) {
            onStatus('Downloading Stockfish...');
            let err = [];
            for (const [jsUrl, wasmUrl] of SF_URLS) {
                try {
                    jsText = await gmFetch(jsUrl, 'text');
                    wasmBuf = await gmFetch(wasmUrl, 'bin');
                    break;
                } catch (e) { err.push(String(e)); }
            }
            if (!jsText || !wasmBuf) throw new Error('Gagal download: ' + err.join(', '));
            try {
                let binStr = '';
                const u8 = new Uint8Array(wasmBuf);
                for (let i = 0; i < u8.length; i += 8192) binStr += String.fromCharCode.apply(null, u8.subarray(i, i + 8192));
                _gmSet(cacheKey, { js: jsText, wasm: btoa(binStr) });
            } catch (e) {}
        }

        onStatus('Starting engine...');
        const wasmUrl = URL.createObjectURL(new Blob([wasmBuf], { type: 'application/wasm' }));
        const jsUrl = URL.createObjectURL(new Blob([jsText], { type: 'text/javascript' })) + '#' + encodeURIComponent(wasmUrl);
        const worker = new Worker(jsUrl);
        let lineCb = null;
        worker.addEventListener('message', (e) => { if (typeof e.data === 'string' && lineCb) lineCb(e.data); });

        const waitFor = (pred, ms) => new Promise((resolve, reject) => {
            const timer = setTimeout(() => reject(new Error('Engine timeout')), ms);
            const prev = lineCb;
            lineCb = (l) => { if (prev) prev(l); if (pred(l)) { clearTimeout(timer); lineCb = prev; resolve(l); } };
        });

        const uciOk = waitFor(l => l.trim() === 'uciok', 15000);
        worker.postMessage('uci');
        await uciOk;
        worker.postMessage('setoption name Hash value 64');
        worker.postMessage('setoption name Threads value 1');
        const ready = waitFor(l => l.trim() === 'readyok', 10000);
        worker.postMessage('isready');
        await ready;

        return {
            worker,
            stop() {
                try { worker.postMessage('stop'); } catch (e) {}
            },
            async analyze(fen, depth = 13, multipv = 4) {
                return new Promise((resolve, reject) => {
                    const lines = new Map();
                    worker.postMessage('setoption name MultiPV value ' + multipv);
                    worker.postMessage('position fen ' + fen);
                    let settled = false;
                    const timer = setTimeout(() => {
                        if (settled) return;
                        settled = true;
                        worker.postMessage('stop');
                        if (lineCb === handler) lineCb = null;
                        reject(new Error('Timeout'));
                    }, 15000);
                    const handler = (l) => {
                        if (l.startsWith('info ') && l.includes(' score ')) {
                            const t = l.split(/\s+/);
                            let mpv = 1, cp = null, mate = null, pv = [], d = 0;
                            for (let i = 0; i < t.length; i++) {
                                if (t[i] === 'multipv') mpv = Number(t[i + 1]);
                                else if (t[i] === 'depth') d = Number(t[i + 1]);
                                else if (t[i] === 'cp') cp = Number(t[i + 1]);
                                else if (t[i] === 'mate') mate = Number(t[i + 1]);
                                else if (t[i] === 'pv') { pv = t.slice(i + 1); break; }
                            }
                            if (pv.length) lines.set(mpv, { multipv: mpv, cp, mate, pv, depth: d, move: pv[0] });
                        } else if (l.startsWith('bestmove')) {
                            if (settled) return;
                            settled = true;
                            clearTimeout(timer);
                            if (lineCb === handler) lineCb = null;
                            const best = l.split(/\s+/)[1];
                            const list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                            resolve({ best, lines: list });
                        }
                    };
                    lineCb = handler;
                    worker.postMessage('go depth ' + depth);
                });
            },
            async analyzeMovetime(fen, movetime, multipv, onUpdate) {
                return new Promise((resolve, reject) => {
                    const lines = new Map();
                    const linesByDepth = new Map();
                    let highestSeenDepth = 0;
                    let lastCompleteDepth = 0;
                    let lastUpdate = { lines: null, depth: 0, time: 0 };
                    const mpvExpected = multipv || 4;
                    worker.postMessage('setoption name MultiPV value ' + mpvExpected);
                    worker.postMessage('position fen ' + fen);
                    let settled = false;
                    const timer = setTimeout(() => {
                        if (settled) return;
                        settled = true;
                        worker.postMessage('stop');
                        if (lineCb === handler) lineCb = null;
                        reject(new Error('Timeout'));
                    }, movetime + 15000);
                    const handler = (l) => {
                        if (l.startsWith('info ') && l.includes(' score ')) {
                            const t = l.split(/\s+/);
                            let mpv = 1, cp = null, mate = null, pv = [], d = 0;
                            for (let i = 0; i < t.length; i++) {
                                if (t[i] === 'multipv') mpv = Number(t[i + 1]);
                                else if (t[i] === 'depth') d = Number(t[i + 1]);
                                else if (t[i] === 'cp') cp = Number(t[i + 1]);
                                else if (t[i] === 'mate') mate = Number(t[i + 1]);
                                else if (t[i] === 'pv') { pv = t.slice(i + 1); break; }
                            }
                            if (!pv.length) return;
                            const entry = { multipv: mpv, cp, mate, pv, depth: d, move: pv[0] };
                            lines.set(mpv, entry);
                            if (!linesByDepth.has(d)) linesByDepth.set(d, []);
                            linesByDepth.get(d)[mpv - 1] = entry;

                            if (d > highestSeenDepth) {
                                if (highestSeenDepth > lastCompleteDepth) {
                                    const prevArr = linesByDepth.get(highestSeenDepth);
                                    if (prevArr && prevArr[0]) {
                                        lastCompleteDepth = highestSeenDepth;
                                        const prevLines = prevArr.filter(Boolean);
                                        if (onUpdate && shouldUpdateArrow(lastUpdate.lines, prevLines, lastUpdate.depth, lastCompleteDepth, lastUpdate.time)) {
                                            try { onUpdate(prevLines, lastCompleteDepth); } catch (e) {}
                                            lastUpdate = { lines: prevLines, depth: lastCompleteDepth, time: Date.now() };
                                        }
                                    }
                                }
                                highestSeenDepth = d;
                            }

                            if (d > lastCompleteDepth) {
                                const arr = linesByDepth.get(d);
                                let complete = true;
                                for (let i = 0; i < mpvExpected; i++) {
                                    if (!arr[i]) { complete = false; break; }
                                }
                                if (complete) {
                                    lastCompleteDepth = d;
                                    const curLines = arr.filter(Boolean);
                                    if (onUpdate && shouldUpdateArrow(lastUpdate.lines, curLines, lastUpdate.depth, lastCompleteDepth, lastUpdate.time)) {
                                        try { onUpdate(curLines, lastCompleteDepth); } catch (e) {}
                                        lastUpdate = { lines: curLines, depth: lastCompleteDepth, time: Date.now() };
                                    }
                                }
                            }
                        } else if (l.startsWith('bestmove')) {
                            if (settled) return;
                            settled = true;
                            clearTimeout(timer);
                            if (lineCb === handler) lineCb = null;
                            const best = l.split(/\s+/)[1];
                            if (highestSeenDepth > lastCompleteDepth && linesByDepth.has(highestSeenDepth)) {
                                const lastArr = linesByDepth.get(highestSeenDepth);
                                if (lastArr && lastArr[0]) {
                                    lastCompleteDepth = highestSeenDepth;
                                    const lastLines = lastArr.filter(Boolean);
                                    if (onUpdate && shouldUpdateArrow(lastUpdate.lines, lastLines, lastUpdate.depth, lastCompleteDepth, lastUpdate.time)) {
                                        try { onUpdate(lastLines, lastCompleteDepth); } catch (e) {}
                                        lastUpdate = { lines: lastLines, depth: lastCompleteDepth, time: Date.now() };
                                    }
                                }
                            }
                            const list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                            const finalDepth = list.length > 0
                                ? Math.max(...list.map(l => l.depth || 0), lastCompleteDepth)
                                : lastCompleteDepth;
                            resolve({ best, lines: list, depth: finalDepth });
                        }
                    };
                    lineCb = handler;
                    worker.postMessage('go depth ' + DEPTH_CAP + ' movetime ' + movetime);
                });
            }
        };
    }

    function shouldUpdateArrow(oldLines, newLines, oldDepth, newDepth, lastUpdateTime) {
        if (!oldLines || !newLines || !newLines.length) return true;
        if (oldLines[0].move !== newLines[0].move) return true;
        const oldCp = lineScore(oldLines[0]);
        const newCp = lineScore(newLines[0]);
        if (Math.abs(newCp - oldCp) >= 50) return true;
        if (newDepth - oldDepth >= 4) return true;
        if (Date.now() - lastUpdateTime >= 500) return true;
        return false;
    }

    // =========================================================================
    // 9. OVERLAY GAYA CHESS.COM
    // =========================================================================
    const COLORS = {
        brilliant: '#1baca6', great: '#5c8bb0', best: '#81b64c',
        excellent: '#96bc4b', good: '#95af8a', book: '#a88865',
        tricky: '#f7c631', forced: '#60a5fa', inaccuracy: '#f7c631',
        mistake: '#e58f2a', miss: '#ff7769', blunder: '#fa412d',
        alt: '#4ea8de', threat: '#e53935'
    };
    const ICONS = {
        brilliant: '!!', great: '!', best: '★', excellent: '✓',
        good: '✓', book: '📖', tricky: '?!', forced: '➤',
        inaccuracy: '?!', mistake: '?', miss: '✗', blunder: '??'
    };
    const DARK_TEXT_CLASSES = new Set(['tricky', 'inaccuracy', 'mistake']);

    const SVGNS = 'http://www.w3.org/2000/svg';
    const ovHost = document.createElement('div');
    ovHost.style.cssText = 'position:fixed;left:0;top:0;width:0;height:0;pointer-events:none;z-index:2147483000;';
    const ovSvg = document.createElementNS(SVGNS, 'svg');
    ovSvg.setAttribute('viewBox', '0 0 8 8');
    ovSvg.style.cssText = 'position:absolute;left:0;top:0;width:100%;height:100%;overflow:visible;pointer-events:none;';
    ovHost.appendChild(ovSvg);

    let ovBoardEl = null, ovRaf = 0;
    function ovEnsureMounted() { if (!ovHost.isConnected) document.documentElement.appendChild(ovHost); }
    function ovPosition() {
        if (!ovBoardEl || !ovBoardEl.isConnected) { ovHost.style.width = '0'; ovHost.style.height = '0'; return; }
        const r = ovBoardEl.getBoundingClientRect();
        ovHost.style.left = r.left + 'px';
        ovHost.style.top = r.top + 'px';
        ovHost.style.width = r.width + 'px';
        ovHost.style.height = r.height + 'px';
    }
    function ovClear() {
        while (ovSvg.firstChild) ovSvg.removeChild(ovSvg.firstChild);
        if (ovRaf) { cancelAnimationFrame(ovRaf); ovRaf = 0; }
    }
    function elSvg(tag, attrs) {
        const e = document.createElementNS(SVGNS, tag);
        for (const k in attrs) e.setAttribute(k, attrs[k]);
        ovSvg.appendChild(e);
        return e;
    }
    function cellCenter(sq, flipped) {
        const f = fileOf(sq), r = rankOf(sq);
        return [(flipped ? 7 - f : f) + 0.5, (flipped ? r : 7 - r) + 0.5];
    }

    function ovDrawArrow(from, to, flipped, color, thickness, opacity, opts = {}) {
        const [fx, fy] = cellCenter(from, flipped);
        const [tx, ty] = cellCenter(to, flipped);
        const dx = tx - fx, dy = ty - fy;
        const absDx = Math.abs(dx), absDy = Math.abs(dy);
        const isKnight = opts.knight || (Math.abs(absDx - 1) < 0.01 && Math.abs(absDy - 2) < 0.01) || (Math.abs(absDx - 2) < 0.01 && Math.abs(absDy - 1) < 0.01);
        const headLen = thickness * 2.1;
        const headHalf = thickness * 1.35;

        function addArrowHead(x1, y1, x2, y2) {
            const ddx = x2 - x1, ddy = y2 - y1;
            const len = Math.hypot(ddx, ddy) || 1;
            const ux = ddx / len, uy = ddy / len;
            const bx = x2 - ux * headLen, by = y2 - uy * headLen;
            const px = -uy, py = ux;
            elSvg('polygon', {
                points: `${x2},${y2} ${bx + px * headHalf},${by + py * headHalf} ${bx - px * headHalf},${by - py * headHalf}`,
                fill: color, opacity: opacity, stroke: 'rgba(0,0,0,0.25)', 'stroke-width': 0.02
            });
        }

        if (isKnight) {
            const firstVertical = absDy >= absDx;
            const cornerX = firstVertical ? fx : tx;
            const cornerY = firstVertical ? ty : fy;
            elSvg('path', {
                d: `M ${fx} ${fy} L ${cornerX} ${cornerY} L ${tx} ${ty}`,
                fill: 'none', stroke: color, 'stroke-width': thickness,
                'stroke-linecap': 'round', 'stroke-linejoin': 'round', opacity
            });
            addArrowHead(cornerX, cornerY, tx, ty);
        } else {
            const len = Math.hypot(dx, dy) || 1;
            const ux = dx / len, uy = dy / len;
            const startGap = 0.30, endGap = headLen;
            const lx1 = fx + ux * startGap, ly1 = fy + uy * startGap;
            const lx2 = tx - ux * endGap, ly2 = ty - uy * endGap;
            elSvg('line', {
                x1: lx1, y1: ly1, x2: lx2, y2: ly2,
                stroke: color, 'stroke-width': thickness, 'stroke-linecap': 'round', opacity
            });
            const px = -uy, py = ux;
            elSvg('polygon', {
                points: `${tx},${ty} ${lx2 + px * headHalf},${ly2 + py * headHalf} ${lx2 - px * headHalf},${ly2 - py * headHalf}`,
                fill: color, opacity, stroke: 'rgba(0,0,0,0.25)', 'stroke-width': 0.02
            });
        }
    }

    function ovDrawBadge(sq, flipped, cls) {
        const color = COLORS[cls] || COLORS.best;
        const icon = ICONS[cls] || '★';
        const [cx0, cy0] = cellCenter(sq, flipped);
        const cx = cx0 + 0.28, cy = cy0 - 0.28, rad = 0.21;
        elSvg('circle', { cx, cy, r: rad, fill: color, stroke: '#ffffff', 'stroke-width': 0.035 });
        const textColor = DARK_TEXT_CLASSES.has(cls) ? '#1b1b1b' : '#ffffff';
        const t = elSvg('text', {
            x: cx, y: cy + rad * 0.42, 'text-anchor': 'middle',
            'font-size': rad * 1.15, 'font-weight': 900, fill: textColor,
            'font-family': 'system-ui, Arial, sans-serif', 'pointer-events': 'none'
        });
        t.textContent = icon;
    }

    function ovRender(boardEl, flipped, panahList, badgeInfo, threats) {
        ovEnsureMounted();
        ovBoardEl = boardEl;
        ovClear();
        ovPosition();
        if (!boardEl || !boardEl.isConnected) return;

        if (panahList && panahList.length) {
            for (let i = panahList.length - 1; i >= 0; i--) {
                const p = panahList[i];
                const isMain = i === 0;
                const col = COLORS[p.cls] || COLORS.best;
                ovDrawArrow(p.from, p.to, flipped, col, isMain ? 0.20 : 0.13, isMain ? 0.95 : 0.78, { knight: p.knight });
            }
        }
        if (threats && threats.length) {
            for (const th of threats) ovDrawArrow(th.from, th.to, flipped, COLORS.threat, 0.15, 0.85);
        }
        if (badgeInfo) ovDrawBadge(badgeInfo.to, flipped, badgeInfo.cls);

        const loop = () => {
            if (!ovBoardEl || !ovBoardEl.isConnected) { ovClear(); return; }
            ovPosition();
            ovRaf = requestAnimationFrame(loop);
        };
        ovRaf = requestAnimationFrame(loop);
    }

    // =========================================================================
    // 10. UI: "My Engine ⚙️" DRAGGABLE + PANEL
    // =========================================================================
    let enabled = _gmGet('cc_enabled_v60', true);
    let humanMode = _gmGet('cc_human_v60', true);
    let eloSetting = _gmGet('cc_elo_v60', 'auto');
    let thinkIdx = _gmGet('cc_think_v642', 2); // 0=Instant,1=Fast,2=Normal,3=Deep
    let autoPlayOn = _gmGet('cc_autoplay_v60', false);
    let autoPlayAcknowledged = _gmGet('cc_autoplay_ack_v60', false);
    let repertoire = _gmGet('cc_repertoire_v60', { white: 'Italian Game', black: 'Sicilian Defense' });
    let panelOpen = false;
    let btnPos = _gmGet('cc_btn_pos_v60', { x: null, y: 14 });

    const uiRoot = document.createElement('div');
    uiRoot.style.cssText = 'position:fixed;z-index:2147483500;font-family:system-ui,Arial,sans-serif;';
    uiRoot.style.top = btnPos.y + 'px';
    if (btnPos.x === null) uiRoot.style.right = '14px';
    else { uiRoot.style.left = btnPos.x + 'px'; }

    const mainBtn = document.createElement('button');
    mainBtn.id = 'my-engine-btn';
    mainBtn.style.cssText = 'all:unset;cursor:pointer;background:#262421;color:#f0f0f0;padding:6px 12px;border-radius:18px;box-shadow:0 4px 12px rgba(0,0,0,.55);display:flex;align-items:center;gap:6px;font-size:12px;font-weight:700;user-select:none;touch-action:none;border:1px solid #3a3a3a;';
    const mainBtnText = document.createElement('span');
    mainBtnText.textContent = 'My Engine';
    mainBtnText.style.cssText = 'letter-spacing:0.3px;';
    const mainBtnIcon = document.createElement('span');
    mainBtnIcon.textContent = '⚙️';
    mainBtnIcon.style.cssText = 'font-size:14px;line-height:1;';
    mainBtn.appendChild(mainBtnText);
    mainBtn.appendChild(mainBtnIcon);
    uiRoot.appendChild(mainBtn);

    const panel = document.createElement('div');
    panel.style.cssText = 'margin-top:8px;background:#262421;color:#f0f0f0;border-radius:10px;box-shadow:0 4px 16px rgba(0,0,0,.5);padding:10px;display:none;flex-direction:column;gap:7px;font-size:12px;min-width:210px;max-width:240px;';
    uiRoot.appendChild(panel);

    const panelHeader = document.createElement('div');
    panelHeader.style.cssText = 'font-weight:700;font-size:12px;color:#81b64c;margin-bottom:2px;';
    panelHeader.textContent = '⚙️ Pengaturan · V6.4.2';
    panel.appendChild(panelHeader);

    const uiRow1 = document.createElement('div');
    uiRow1.style.cssText = 'display:flex;align-items:center;gap:6px;';
    const uiToggle = document.createElement('button');
    uiToggle.style.cssText = 'all:unset;cursor:pointer;padding:4px 10px;border-radius:6px;font-weight:700;font-size:11px;background:#81b64c;color:#111;flex:1;text-align:center;';
    uiRow1.appendChild(uiToggle);
    panel.appendChild(uiRow1);

    const uiRow2 = document.createElement('div');
    uiRow2.style.cssText = 'display:flex;align-items:center;gap:6px;';
    const uiHuman = document.createElement('button');
    uiHuman.style.cssText = 'all:unset;cursor:pointer;padding:3px 8px;border-radius:6px;font-weight:700;font-size:11px;background:#323a4d;color:#fff;flex:1;text-align:center;';
    uiRow2.appendChild(uiHuman);
    panel.appendChild(uiRow2);

    const uiRow3 = document.createElement('div');
    uiRow3.style.cssText = 'display:flex;align-items:center;gap:6px;';
    const uiElo = document.createElement('select');
    uiElo.style.cssText = 'all:unset;background:#161a24;color:#fff;border:1px solid #3d4660;border-radius:6px;padding:3px 6px;font-size:11px;cursor:pointer;flex:1;text-align:center;';
    for (const v of ['auto', '800', '1200', '1600', '2000', '2400']) {
        const opt = document.createElement('option');
        opt.value = v; opt.textContent = v === 'auto' ? 'ELO: Auto' : 'ELO ' + v;
        uiElo.appendChild(opt);
    }
    uiRow3.appendChild(uiElo);
    panel.appendChild(uiRow3);

    const uiRowManual = document.createElement('div');
    uiRowManual.style.cssText = 'display:flex;align-items:center;gap:6px;';
    const uiThink = document.createElement('button');
    uiThink.style.cssText = 'all:unset;cursor:pointer;padding:3px 8px;border-radius:6px;font-weight:700;font-size:11px;background:#323a4d;color:#fff;flex:1;text-align:center;';
    uiRowManual.appendChild(uiThink);
    panel.appendChild(uiRowManual);

    const uiRow4 = document.createElement('div');
    uiRow4.style.cssText = 'display:flex;flex-direction:column;gap:4px;font-size:11px;';
    const uiRepWhite = document.createElement('select');
    uiRepWhite.style.cssText = 'all:unset;background:#161a24;color:#fff;border:1px solid #3d4660;border-radius:6px;padding:3px 6px;font-size:11px;cursor:pointer;';
    for (const { name, side } of gambits.names().filter(x => x.side === 'w')) {
        const opt = document.createElement('option');
        opt.value = name; opt.textContent = 'White: ' + name;
        uiRepWhite.appendChild(opt);
    }
    uiRepWhite.value = repertoire.white || '';
    const uiRepBlack = document.createElement('select');
    uiRepBlack.style.cssText = 'all:unset;background:#161a24;color:#fff;border:1px solid #3d4660;border-radius:6px;padding:3px 6px;font-size:11px;cursor:pointer;';
    for (const { name, side } of gambits.names().filter(x => x.side === 'b')) {
        const opt = document.createElement('option');
        opt.value = name; opt.textContent = 'Black: ' + name;
        uiRepBlack.appendChild(opt);
    }
    uiRepBlack.value = repertoire.black || '';
    uiRow4.appendChild(uiRepWhite);
    uiRow4.appendChild(uiRepBlack);
    panel.appendChild(uiRow4);

    const uiRowAuto = document.createElement('div');
    uiRowAuto.style.cssText = 'display:flex;align-items:center;gap:6px;';
    const uiAutoPlay = document.createElement('button');
    uiAutoPlay.style.cssText = 'all:unset;cursor:pointer;padding:4px 10px;border-radius:6px;font-weight:700;font-size:11px;background:#323a4d;color:#fff;flex:1;text-align:center;';
    uiRowAuto.appendChild(uiAutoPlay);
    panel.appendChild(uiRowAuto);

    const uiAutoInfo = document.createElement('div');
    uiAutoInfo.style.cssText = 'font-size:10px;color:#ffb3b3;opacity:.9;';
    uiAutoInfo.textContent = 'Auto-Play: clock-adaptive (≤20s→50ms, 20-30s→0.5s, 30-40s→1.5s, 40-60s→2.5s, >60s natural 0.6-8s). Manual: Instant 0.25s / Fast 1s / Normal 3s / Deep 5s.';
    panel.appendChild(uiAutoInfo);

    const uiHL = document.createElement('div');
    uiHL.style.cssText = 'font-size:11px;color:#c8d8ff;opacity:.92;';
    panel.appendChild(uiHL);

    const uiEloInfo = document.createElement('div');
    uiEloInfo.style.cssText = 'font-size:10px;color:#d8c58a;opacity:.95;';
    uiEloInfo.textContent = 'Dynamic ELO: menunggu rating halaman';
    panel.appendChild(uiEloInfo);

    const uiProfile = document.createElement('div');
    uiProfile.style.cssText = 'font-size:11px;color:#9fd2ff;opacity:.9;';
    panel.appendChild(uiProfile);

    const uiStatus = document.createElement('div');
    uiStatus.style.cssText = 'font-size:10px;color:#d8d8d8;border-top:1px solid #444;padding-top:6px;';
    uiStatus.textContent = 'Engine: menunggu papan';
    panel.appendChild(uiStatus);

    const uiModeNote = document.createElement('div');
    uiModeNote.style.cssText = 'font-size:10px;color:#aeb6c2;line-height:1.35;';
    uiModeNote.textContent = 'V6.4.2: Manual respon stabil (panah sekali render), Auto clock-adaptive anti-flag.';
    panel.appendChild(uiModeNote);

    document.documentElement.appendChild(uiRoot);

    let dragging = false, dragStartX = 0, dragStartY = 0, dragMoved = false;
    function setRootPos(x, y) {
        const w = window.innerWidth, h = window.innerHeight;
        const rootW = Math.max(44, uiRoot.getBoundingClientRect().width || 44);
        const rootH = Math.max(44, uiRoot.getBoundingClientRect().height || 44);
        x = Math.max(0, Math.min(Math.max(0, w - rootW), x));
        y = Math.max(0, Math.min(Math.max(0, h - Math.min(rootH, h)), y));
        uiRoot.style.left = x + 'px';
        uiRoot.style.top = y + 'px';
        uiRoot.style.right = 'auto';
        btnPos = { x, y };
    }
    mainBtn.addEventListener('pointerdown', (e) => {
        dragging = true; dragMoved = false;
        dragStartX = e.clientX; dragStartY = e.clientY;
        const r = uiRoot.getBoundingClientRect();
        mainBtn.setPointerCapture(e.pointerId);
        mainBtn._offsetX = e.clientX - r.left;
        mainBtn._offsetY = e.clientY - r.top;
    });
    mainBtn.addEventListener('pointermove', (e) => {
        if (!dragging) return;
        if (Math.abs(e.clientX - dragStartX) > 4 || Math.abs(e.clientY - dragStartY) > 4) dragMoved = true;
        setRootPos(e.clientX - mainBtn._offsetX, e.clientY - mainBtn._offsetY);
    });
    mainBtn.addEventListener('pointerup', () => {
        if (dragging && dragMoved) {
            try { _gmSet('cc_btn_pos_v60', btnPos); } catch (err) {}
        }
        dragging = false;
    });
    mainBtn.addEventListener('click', () => {
        if (dragMoved) { dragMoved = false; return; }
        panelOpen = !panelOpen;
        panel.style.display = panelOpen ? 'flex' : 'none';
    });

    let latestRatings = { me: null, opp: null, effective: ACC.DEFAULT_ELO };
    let lastProfText = '';
    let lastMode = '';
    let lastDepth = 0;

    function refreshAutoPlayBtn() {
        uiAutoPlay.textContent = autoPlayOn ? 'Auto-Play: ON' : 'Auto-Play: OFF';
        uiAutoPlay.style.background = autoPlayOn ? '#dc2626' : '#323a4d';
        uiAutoPlay.style.color = '#fff';
        mainBtnText.textContent = autoPlayOn ? 'My Engine (Auto)' : 'My Engine';
        mainBtn.style.borderColor = autoPlayOn ? '#dc2626' : '#3a3a3a';
    }

    function refreshUI() {
        uiEloInfo.textContent = eloSetting === 'auto'
            ? ('Dynamic ELO: ' + (latestRatings.me ? latestRatings.me : '?') + ' vs ' + (latestRatings.opp ? latestRatings.opp : '?') + ' → ' + latestRatings.effective + (latestRatings.me || latestRatings.opp ? '' : ' (cadangan)'))
            : ('ELO manual: ' + eloSetting);
        uiToggle.textContent = enabled ? 'Analisis: ON' : 'Analisis: OFF';
        uiToggle.style.background = enabled ? '#81b64c' : '#555';
        uiToggle.style.color = enabled ? '#111' : '#ddd';
        uiHuman.textContent = humanMode ? 'Human: ON' : 'Human: OFF';
        uiHuman.style.background = humanMode ? '#3b82f6' : '#323a4d';
        uiElo.value = eloSetting;
        uiThink.textContent = 'Respon: ' + THINK_NAMES[thinkIdx] + ' (' + (THINK_MS[thinkIdx] / 1000) + 's)';
        if (humanMode) {
            const mean = meter.n ? meter.mean().toFixed(1) : '-';
            uiHL.textContent = 'Akurasi: ' + mean + '% (target ' + meter.target.toFixed(0) + '%) · langkah: ' + meter.n +
                (lastMode ? ' · mode: ' + lastMode : '') +
                ' · depth: ' + lastDepth;
        } else {
            uiHL.textContent = 'Human-Like OFF — depth: ' + lastDepth;
        }
        uiRepWhite.value = repertoire.white || '';
        uiRepBlack.value = repertoire.black || '';
        refreshAutoPlayBtn();
    }
    function setStatus(s) {
        mainBtn.title = 'Chess Analyzer · ' + s;
        uiStatus.textContent = 'Engine: ' + s;
        uiStatus.style.color = /error|gagal|timeout|skakmat/i.test(s) ? '#ff7769' : (/siap|ready/i.test(s) ? '#81b64c' : '#d8c58a');
        mainBtnIcon.textContent = /download|starting|memuat|berpikir/i.test(s) ? '⏳' : (/error|gagal|timeout/i.test(s) ? '⚠️' : '⚙️');
    }

    uiToggle.addEventListener('click', () => {
        enabled = !enabled;
        _gmSet('cc_enabled_v60', enabled);
        if (!enabled) { ovClear(); lastSig = ''; }
        else { lastSig = ''; }
        refreshUI();
    });
    uiHuman.addEventListener('click', () => {
        humanMode = !humanMode;
        _gmSet('cc_human_v60', humanMode);
        refreshUI();
        if (enabled) lastSig = '';
    });
    uiElo.addEventListener('change', () => {
        eloSetting = uiElo.value;
        _gmSet('cc_elo_v60', eloSetting);
        if (enabled) lastSig = '';
    });
    uiThink.addEventListener('click', () => {
        thinkIdx = (thinkIdx + 1) % THINK_NAMES.length;
        _gmSet('cc_think_v642', thinkIdx);
        refreshUI();
        if (enabled) lastSig = '';
    });
    uiAutoPlay.addEventListener('click', () => {
        if (!autoPlayOn && !autoPlayAcknowledged) {
            const ok = confirm(
                '⚠️ PERINGATAN AUTO-PLAY\n\n' +
                'Auto-Play akan menggerakkan bidak Anda secara otomatis.\n' +
                'Ini MELANGGAR ToS Chess.com / Lichess dan dapat menyebabkan BAN AKUN.\n\n' +
                'Gunakan HANYA untuk:\n' +
                '• Latihan vs bot\n' +
                '• Analysis board\n' +
                '• Belajar pola\n\n' +
                'JANGAN pakai di game rated / turnamen.\n\n' +
                'Lanjutkan?'
            );
            if (!ok) return;
            autoPlayAcknowledged = true;
            _gmSet('cc_autoplay_ack_v60', true);
        }
        autoPlayOn = !autoPlayOn;
        _gmSet('cc_autoplay_v60', autoPlayOn);
        refreshAutoPlayBtn();
        autoPlayLastSig = '';
        if (autoPlayOn) setStatus('Auto-Play ON — menunggu giliran');
        else setStatus('Auto-Play OFF');
    });
    uiRepWhite.addEventListener('change', () => {
        repertoire = { white: uiRepWhite.value, black: uiRepBlack.value };
        _gmSet('cc_repertoire_v60', repertoire);
        if (enabled) lastSig = '';
    });
    uiRepBlack.addEventListener('change', () => {
        repertoire = { white: uiRepWhite.value, black: uiRepBlack.value };
        _gmSet('cc_repertoire_v60', repertoire);
        if (enabled) lastSig = '';
    });

    // =========================================================================
    // 11. AUTO-PLAY
    // =========================================================================
    let autoPlayBusy = false;
    let autoPlayLastSig = '';

    /**
     * V6.4.2: naturalDelay — clock-adaptive seperti 5.9.
     * TANPA else clamp 2000ms. Jika clock tidak terbaca → natural penuh.
     */
    function naturalDelay(lines, clockSec) {
        let base = 1920;
        if (lines && lines.length >= 2) {
            const w0 = winPct(lineScore(lines[0]));
            const w1 = winPct(lineScore(lines[1]));
            const spread = Math.abs(w0 - w1);
            if (spread < 5) base += 2000;
            else if (spread < 15) base += 1000;
            else if (spread > 30) base -= 500;
        }
        const variance = 0.5 + Math.random() * 1.0;
        let delay = base * variance;
        delay = Math.max(600, Math.min(8000, delay));

        if (clockSec !== null && clockSec !== undefined && Number.isFinite(clockSec)) {
            const cs = Number(clockSec);
            if (cs > 60) {
                // natural biasa (0.6–8s)
            } else if (cs >= 40) {
                delay = Math.min(delay, 2500);
            } else if (cs >= 30) {
                delay = Math.min(delay, 1500);
            } else if (cs >= 20) {
                delay = Math.min(delay, 500);
            } else {
                delay = 50; // ≤20s anti-flag
            }
        }
        delay = Math.max(50, Math.min(8000, delay));
        return Math.round(delay);
    }

    function fireClickEvent(el, x, y, isRight) {
        const opts = {
            bubbles: true, cancelable: true, composed: true,
            view: window, clientX: x, clientY: y, screenX: x, screenY: y,
            button: isRight ? 2 : 0, buttons: isRight ? 2 : 1
        };
        try {
            el.dispatchEvent(new PointerEvent('pointerdown', Object.assign({ pointerId: 1, pointerType: 'mouse', isPrimary: true }, opts)));
        } catch (e) {}
        try { el.dispatchEvent(new MouseEvent('mousedown', opts)); } catch (e) {}
        try {
            el.dispatchEvent(new PointerEvent('pointerup', Object.assign({ pointerId: 1, pointerType: 'mouse', isPrimary: true }, opts, { buttons: 0, button: isRight ? 2 : 0 })));
        } catch (e) {}
        try { el.dispatchEvent(new MouseEvent('mouseup', Object.assign({}, opts, { buttons: 0, button: isRight ? 2 : 0 }))); } catch (e) {}
        if (!isRight) {
            try { el.dispatchEvent(new MouseEvent('click', opts)); } catch (e) {}
        }
    }

    function squareCenterOnScreen(rect, sqIdx, flipped) {
        const f = fileOf(sqIdx), r = rankOf(sqIdx);
        const col = flipped ? 7 - f : f;
        const row = flipped ? r : 7 - r;
        return {
            x: rect.left + (col + 0.5) * rect.width / 8,
            y: rect.top + (row + 0.5) * rect.height / 8
        };
    }

    async function tryAutoMove(rd, moveUci) {
        const mv = parseUci(moveUci);
        if (!mv) return false;

        try {
            const boardEl = rd.el;
            let gameEl = boardEl;
            let game = null;
            for (let k = 0; k < 3 && gameEl; k++) {
                try {
                    if (gameEl.game && typeof gameEl.game.move === 'function') { game = gameEl.game; break; }
                    gameEl = gameEl.wrappedJSObject || gameEl.parentElement;
                } catch (e) { gameEl = gameEl.parentElement; }
            }
            if (game) {
                try {
                    const from = sqName(mv.from);
                    const to = sqName(mv.to);
                    const obj = { from, to, animate: false, userGenerated: true };
                    if (mv.promo) obj.promotion = mv.promo;
                    const res = game.move(obj);
                    if (res) return true;
                    const rdAfter = readBoard();
                    if (rdAfter && !sameBoard(rdAfter.board, rd.board)) return true;
                } catch (e) {}
            }
        } catch (e) {}

        const boardEl = rd.el;
        const a = squareCenterOnScreen(rd.rect, mv.from, rd.flipped);
        const b = squareCenterOnScreen(rd.rect, mv.to, rd.flipped);

        const elA = document.elementFromPoint(a.x, a.y) || boardEl;
        const elB = document.elementFromPoint(b.x, b.y) || boardEl;

        fireClickEvent(elA, a.x, a.y, false);
        await new Promise(r => setTimeout(r, 60 + Math.random() * 40));
        fireClickEvent(elB, b.x, b.y, false);

        const before = rd.board.join('');
        for (let i = 0; i < 25; i++) {
            await new Promise(r => setTimeout(r, 80));
            const rdNow = readBoard();
            if (rdNow && rdNow.board.join('') !== before) {
                return true;
            }
        }
        return false;
    }

    async function autoPlayTick(rd, obs, lines, moveUci, depthFromTick, delayOverride) {
        if (!autoPlayOn) return;
        if (autoPlayBusy) return;
        if (!rd || !obs || !lines || !moveUci) return;
        if (obs.turn !== rd.bottom) return;
        if (obs.turnStatus !== 'confirmed' && obs.turnStatus !== 'inferred') return;

        const sig = rd.board.join('') + obs.turn;
        if (sig === autoPlayLastSig) return;
        autoPlayLastSig = sig;
        autoPlayBusy = true;

        try {
            let delay;
            if (typeof delayOverride === 'number' && delayOverride >= 0) {
                // minimal 50ms anti-deteksi "instan move"
                delay = Math.max(50, delayOverride);
            } else {
                const clockSec = readClock(rd);
                delay = naturalDelay(lines, clockSec);
            }
            if (delay > 0) {
                setStatus('Auto-Play: delay ' + delay + 'ms' + (typeof depthFromTick === 'number' ? ' · depth ' + depthFromTick : ''));
                await new Promise(r => setTimeout(r, delay));
            }

            const rdNow = readBoard();
            if (!rdNow || rdNow.board.join('') !== rd.board.join('')) {
                autoPlayBusy = false;
                return;
            }
            const obsNow = tracker.observe(rdNow.board, rdNow.last, rdNow.bottom);
            if (!obsNow || obsNow.turn !== rdNow.bottom) {
                autoPlayBusy = false;
                return;
            }

            const ok = await tryAutoMove(rdNow, moveUci);
            if (!ok) {
                setStatus('Auto-Play: gagal klik, coba manual');
                autoPlayLastSig = '';
            } else {
                setStatus('Auto-Play: langkah dimainkan');
            }
        } catch (e) {
            setStatus('Auto-Play error: ' + String(e && e.message || e).slice(0, 60));
        } finally {
            autoPlayBusy = false;
        }
    }

    // =========================================================================
    // 12. LOOP ANALISIS
    // =========================================================================
    let engine = null;
    const tracker = new PositionTracker();
    let lastBoardSaved = null;
    let lastBestForPrev = null;
    let lastLinesForPrev = null;
    const meter = new Meter();
    let oppPlies = [];
    let oppTimes = [];
    let lastOppMoveAt = 0;
    let activeOppName = null;
    const predictionCache = new Map();
    const PCA_CACHE_LIMIT = 24;
    let analysisGeneration = 0;

    let lastSig = '', busy = false;

    function computeThreats(board, turn) {
        const opp = other(turn);
        const out = [];
        const seen = new Set();
        for (let i = 0; i < 64; i++) {
            const pc = board[i];
            if (!pc || pc === '.' || colorOf(pc) !== turn || pc.toLowerCase() === 'k') continue;
            const att = attackersOf(board, i, opp);
            if (!att.length) continue;
            const val = PIECE_VALUE[pc.toLowerCase()] || 0;
            const lowest = Math.min(...att.map(a => PIECE_VALUE[board[a].toLowerCase()] || 0));
            if (lowest < val || att.length > 1) {
                for (const a of att) {
                    const key = a + '-' + i;
                    if (seen.has(key)) continue;
                    seen.add(key);
                    out.push({ from: a, to: i });
                }
            }
        }
        out.sort((a, b) => (PIECE_VALUE[board[b.to].toLowerCase()] || 0) - (PIECE_VALUE[board[a.to].toLowerCase()] || 0));
        return out.slice(0, 3);
    }

    function classifyMoveSingle(boardBefore, playedUci, bestUci, lines, opts = {}) {
        if (!playedUci) return 'good';
        const mv = parseUci(playedUci);
        if (!mv) return 'good';
        const pc = boardBefore[mv.from];
        if (!pc || pc === '.') return 'good';
        if (opts.legalCount === 1) return 'forced';
        if (opts.isBook) return 'book';
        const l0 = lines && lines[0];
        if (!l0) return 'good';
        if (playedUci === bestUci) {
            const w0 = winPct(lineScore(l0));
            if (w0 >= 45 && w0 < 95 && l0.mate === null && l0.pv && l0.pv.length >= 2) {
                try {
                    const b2 = applyUci(applyUci(boardBefore, l0.pv[0]), l0.pv[1]);
                    const my = colorOf(pc), opp = other(my);
                    const gave = (materialOf(boardBefore, my) - materialOf(boardBefore, opp)) -
                                 (materialOf(b2, my) - materialOf(b2, opp));
                    if (gave >= 2) return 'brilliant';
                } catch (e) {}
            }
            if (l0.mate > 0 && l0.mate <= 5) return 'great';
            return 'best';
        }
        const played = lines.find(l => l.move === playedUci);
        if (!played) return 'good';
        const bestWin = winPct(lineScore(l0));
        const playedWin = winPct(lineScore(played));
        const loss = Math.max(0, bestWin - playedWin);
        const acc = moveAccuracy(loss);
        if (l0.mate > 0 && l0.mate <= 3 && loss >= 5) return 'miss';
        if (bestWin >= 80 && playedWin <= 60 && loss >= 15) return 'miss';
        if (loss >= 25 || acc < 35) return 'blunder';
        if (loss >= 12 || acc < 55) return 'mistake';
        if (loss >= 5 || acc < 75) return 'inaccuracy';
        if (opts.tricky && loss >= 1.5 && loss <= 6 && playedWin >= 45) return 'tricky';
        if (loss <= 1.2 && acc >= 92) return 'excellent';
        return 'good';
    }

    function classifyMoveFull(boardBefore, playedUci, bestUci, lines, opts = {}) {
        if (!playedUci) return 'good';
        const mv = parseUci(playedUci);
        if (!mv) return 'good';
        const pc = boardBefore[mv.from];
        if (!pc || pc === '.') return 'good';
        const mover = colorOf(pc);
        const mySide = opts.mySide || 'w';
        const cls = opts.overrideCls || classifyMoveSingle(boardBefore, playedUci, bestUci, lines, opts);
        const l0 = lines && lines[0];
        const playedLine = lines && lines.find(l => l.move === playedUci);
        const scored = !!(l0 && playedLine);
        const loss = scored ? Math.max(0, winPct(lineScore(l0)) - winPct(lineScore(playedLine))) : null;

        if (mover !== mySide) {
            const after = applyUci(boardBefore, playedUci);
            const target = boardBefore[mv.to];
            const center = new Set(['c4','d4','e4','f4','c5','d5','e5','f5']);
            const toName = sqName(mv.to);
            const isCastle = (mover === 'w' ? pc === 'K' : pc === 'k') && Math.abs(fileOf(mv.to) - fileOf(mv.from)) === 2;
            oppPlies.push({
                move: playedUci, cls, loss, scored,
                capture: target !== '.' || (pc.toLowerCase() === 'p' && fileOf(mv.from) !== fileOf(mv.to)),
                check: kingAttacked(after, other(mover)),
                castle: isCastle, pawnMove: pc.toLowerCase() === 'p',
                centralMove: center.has(toName)
            });
            const prof = summarizeOpponent(oppPlies, activeOppName);
            lastProfText = prof.text;
            uiProfile.textContent = prof.text;
        }
        return cls;
    }

    function buildPanahFromLines(board, lines, obs, repertoire) {
        const panahList = [];
        if (!lines || !lines.length) return panahList;
        const seen = new Set();
        let indicesToShow = [0, 1, 2];

        if (humanMode && lines.length > 1) {
            const cands = lines.slice(0, 4).map(l => ({ move: l.move, cp: l.cp, mate: l.mate }));
            const myRating = Number(latestRatings.me) || 0;
            const oppRating = Number(latestRatings.opp) || 0;
            let elo = eloSetting === 'auto' ? humanEloFor(myRating, oppRating) : parseInt(eloSetting, 10);
            if (myRating || oppRating) {
                latestRatings = { me: myRating || latestRatings.me, opp: oppRating || latestRatings.opp, effective: elo };
            }
            const prof = summarizeOpponent(oppPlies, activeOppName);
            const defensive = (prof.style === 'aggressive' || prof.style === 'tactical');
            const offensive = (prof.style === 'solid' || prof.style === 'positional');
            const picked = humanPick(board, cands, elo, meter, Math.random, { defensive, offensive });
            lastMode = picked.mode || '';
            indicesToShow = [picked.index];
            for (let i = 0; i < lines.length; i++) {
                if (i !== picked.index && indicesToShow.length < 3) indicesToShow.push(i);
            }
        } else {
            lastMode = '';
        }

        for (let k = 0; k < indicesToShow.length; k++) {
            const idxLine = indicesToShow[k];
            const l = lines[idxLine];
            if (!l) continue;
            const mv = parseUci(l.move);
            if (!mv || seen.has(l.move)) continue;
            seen.add(l.move);
            const pc = board[mv.from];
            const isKnight = pc && (pc === 'N' || pc === 'n');
            panahList.push({
                from: mv.from, to: mv.to,
                cls: k === 0 ? 'best' : 'alt',
                knight: !!isKnight
            });
        }
        return panahList;
    }

    function safeBookMove(board, turn, lines, repertoire, threshold = 80) {
        const bookCands = gambits.candidates(board, turn, 2, turn === 'w' ? repertoire.white : repertoire.black);
        if (!bookCands.length) return null;
        const bestLine = lines && lines[0];
        const bestScore = bestLine ? lineScore(bestLine) : null;
        for (const cand of bookCands) {
            const bookLine = lines.find(l => l.move === cand.move);
            if (!bookLine) {
                // V6.4.2: jika lines kosong total, jangan return book buta — tunggu engine
                if (!bestLine) return null;
                return cand;
            }
            if (bestScore !== null) {
                const diff = bestScore - lineScore(bookLine);
                if (diff <= threshold) return cand;
            } else {
                return cand;
            }
        }
        return null;
    }

    async function tickLoop() {
        if (busy) return;
        if (!enabled) return;
        const rd = readBoard();
        if (!rd) { ovClear(); lastSig = ''; return; }
        if (eloSetting === 'auto') {
            const me = Number(rd.myRating) || 0, opp = Number(rd.oppRating) || 0;
            if (me || opp) {
                const next = {
                    me: me || latestRatings.me,
                    opp: opp || latestRatings.opp,
                    effective: humanEloFor(me || latestRatings.me || 0, opp || latestRatings.opp || 0)
                };
                const changed = next.me !== latestRatings.me || next.opp !== latestRatings.opp || next.effective !== latestRatings.effective;
                latestRatings = next;
                if (changed) uiEloInfo.textContent = 'Dynamic ELO: ' + (next.me || '?') + ' vs ' + (next.opp || '?') + ' → ' + next.effective;
            }
        }
        if (rd.oppName && activeOppName && rd.oppName !== activeOppName) {
            commitOpponentGame(activeOppName);
            resetOpponentSession();
            if (lastProfText) uiProfile.textContent = lastProfText;
        }
        if (rd.oppName && rd.oppName !== activeOppName) activeOppName = rd.oppName;
        if (sameBoard(rd.board, START_BOARD) && lastBoardSaved && !sameBoard(lastBoardSaved, START_BOARD)) {
            commitOpponentGame(activeOppName);
            resetOpponentSession();
            lastBoardSaved = null;
            lastBestForPrev = null;
            lastLinesForPrev = null;
            predictionCache.clear();
            meter.reset();
        }

        const obs = tracker.observe(rd.board, rd.last, rd.bottom);
        if (!obs) return;

        const sig = rd.board.join('') + obs.turn + (rd.flipped ? 'f' : 'n');
        if (sig === lastSig) return;
        lastSig = sig;
        ovClear();

        busy = true;
        try {
            if (!engine) {
                setStatus('Memuat Stockfish...');
                engine = await bootStockfish(setStatus);
            }
            setStatus('Berpikir...');

            const generation = ++analysisGeneration;
            const clockSec = readClock(rd);
            const isMyTurn = (obs.turn === rd.bottom);

            // Prediction cache — BACA DULU
            const predictionKey = rd.board.join('') + obs.turn;
            const predicted = predictionCache.get(predictionKey);
            if (predicted && predicted.move && isMyTurn) {
                const pm = parseUci(predicted.move);
                if (pm) {
                    const isKnight = rd.board[pm.from] === 'N' || rd.board[pm.from] === 'n';
                    ovRender(rd.el, rd.flipped,
                        [{ from: pm.from, to: pm.to, cls: 'alt', knight: isKnight }],
                        null, []);
                    setStatus('Prediksi cocok · analisis dimulai');
                }
            }
            if (isMyTurn) {
                for (const key of predictionCache.keys()) {
                    if (key !== predictionKey) predictionCache.delete(key);
                }
                predictionCache.delete(predictionKey);
            }

            // === V6.4.2: Determine mode ===
            const isAutoTurn = autoPlayOn && isMyTurn && obs.turnStatus !== 'unknown';
            let delay = 0;
            let engineTime = 0;
            let useQuickOnly = false;

            if (isAutoTurn) {
                delay = naturalDelay(null, clockSec);
                useQuickOnly = delay < QUICK_ONLY_THRESHOLD_MS;
                engineTime = Math.max(50, delay - CLICK_OVERHEAD_MS);
            }
            // Manual: movetime dari THINK_MS (Instant/Fast/Normal/Deep)

            // Quick-only path (auto delay < 1.5s)
            if (isAutoTurn && useQuickOnly) {
                const startTime = Date.now();
                setStatus('Auto-Play: quick · movetime ' + engineTime + 'ms');
                const quick = await engine.analyzeMovetime(obs.fen, engineTime, 1, null);
                if (generation !== analysisGeneration) return;
                const boardAfterQuick = readBoard();
                if (!boardAfterQuick || !sameBoard(boardAfterQuick.board, rd.board)) return;
                const lines = quick.lines || [];
                lastDepth = quick.depth || 0;
                if (lines.length) {
                    const panahList = buildPanahFromLines(rd.board, lines, obs, repertoire);
                    ovRender(rd.el, rd.flipped, panahList, null, computeThreats(rd.board, obs.turn));
                }
                lastBoardSaved = rd.board.slice();
                lastBestForPrev = quick.best;
                if (lines.length) lastLinesForPrev = lines;
                if (lines.length) {
                    const elapsed = Date.now() - startTime;
                    const remaining = Math.max(0, delay - elapsed - CLICK_OVERHEAD_MS);
                    autoPlayTick(rd, obs, lines, quick.best, lastDepth, remaining);
                }
                return;
            }

            // Normal / manual path
            const startTime = Date.now();
            const movetime = isAutoTurn ? engineTime : (THINK_MS[thinkIdx] || 3000);

            // V6.4.2: AUTO → onUpdate throttled 500ms (hanya saat giliran kita).
            //         MANUAL → tanpa onUpdate (panah sekali render di akhir, stabil).
            let lastAutoOvAt = 0;
            const autoOnUpdate = (lines, depth) => {
                if (generation !== analysisGeneration) return;
                lastDepth = depth;
                if (!isMyTurn) return; // panah stabil saat giliran musuh
                const now = Date.now();
                if (now - lastAutoOvAt < AUTO_OV_UPDATE_INTERVAL_MS) return;
                lastAutoOvAt = now;
                const panahList = buildPanahFromLines(rd.board, lines, obs, repertoire);
                ovRender(rd.el, rd.flipped, panahList, null, computeThreats(rd.board, obs.turn));
                setStatus('Auto-Play: movetime ' + movetime + 'ms · depth ' + depth);
            };

            const onUpdate = isAutoTurn ? autoOnUpdate : null;
            const res = await engine.analyzeMovetime(obs.fen, movetime, 4, onUpdate);
            if (generation !== analysisGeneration) return;
            const boardAfter = readBoard();
            if (!boardAfter || !sameBoard(boardAfter.board, rd.board)) return;

            const lines = res.lines || [];
            lastDepth = res.depth || 0;
            if (!lines.length) {
                const isMate = kingAttacked(rd.board, obs.turn);
                setStatus(isMate ? 'Skakmat!' : 'Stalemate / tidak ada langkah legal');
                return;
            }

            // Prediction cache
            if (!isMyTurn) {
                for (const line of lines) {
                    if (!line || !Array.isArray(line.pv) || line.pv.length < 2) continue;
                    const oppMove = line.pv[0];
                    const ourReply = line.pv[1];
                    const predictedBoard = applyUci(rd.board, oppMove);
                    if (sameBoard(predictedBoard, rd.board)) continue;
                    const key = predictedBoard.join('') + rd.bottom;
                    const existing = predictionCache.get(key);
                    if (existing) {
                        existing.alternatives = existing.alternatives || [];
                        if (existing.move !== ourReply) {
                            existing.alternatives.push({ move: ourReply, depth: line.depth || lastDepth });
                        }
                    } else {
                        predictionCache.set(key, {
                            move: ourReply,
                            depth: line.depth || lastDepth,
                            alternatives: []
                        });
                    }
                }
                while (predictionCache.size > PCA_CACHE_LIMIT) {
                    predictionCache.delete(predictionCache.keys().next().value);
                }
            }

            // Classification
            let badgeInfo = null;
            if (lastBoardSaved && !sameBoard(lastBoardSaved, rd.board) && lastBestForPrev) {
                const played = inferMove(lastBoardSaved, rd.board);
                if (played) {
                    const mv = parseUci(played);
                    if (mv) {
                        const mySide = obs.turn === 'w' ? 'b' : 'w';
                        const mover = colorOf(lastBoardSaved[mv.from]);

                        const l0 = lastLinesForPrev && lastLinesForPrev[0];
                        const playedLine = lastLinesForPrev && lastLinesForPrev.find(l => l.move === played);

                        let reanalyzedCls = null;
                        if (l0 && !playedLine && !autoPlayOn) {
                            try {
                                const after = await engine.analyze(obs.fen, 10, 1);
                                if (after.lines && after.lines[0]) {
                                    const wBefore = winPct(lineScore(l0));
                                    const wAfter = 100 - winPct(lineScore(after.lines[0]));
                                    const loss2 = Math.max(0, wBefore - wAfter);

                                    if (loss2 >= 25) reanalyzedCls = 'blunder';
                                    else if (loss2 >= 12) reanalyzedCls = 'mistake';
                                    else if (loss2 >= 5) reanalyzedCls = 'inaccuracy';
                                    else if (loss2 <= 1.2) reanalyzedCls = 'excellent';
                                    else reanalyzedCls = 'good';

                                    if (mover === mySide) {
                                        meter.add(moveAccuracy(loss2));
                                    }
                                }
                            } catch (e) {}
                        }

                        const cls = classifyMoveFull(lastBoardSaved, played, lastBestForPrev, lastLinesForPrev, {
                            mySide, isBook: false, overrideCls: reanalyzedCls
                        });

                        if (!reanalyzedCls && mover === mySide && l0 && playedLine) {
                            const loss = Math.max(0, winPct(lineScore(l0)) - winPct(lineScore(playedLine)));
                            meter.add(moveAccuracy(loss));
                        }

                        badgeInfo = { to: mv.to, cls };
                        refreshUI();
                    }
                }
            }

            // Book move
            const bookMove = safeBookMove(rd.board, obs.turn, lines, repertoire, 80);

            // Build panah
            let panahList;
            if (bookMove && isMyTurn) {
                const mv = parseUci(bookMove.move);
                if (mv) {
                    const isKnight = rd.board[mv.from] === 'N' || rd.board[mv.from] === 'n';
                    panahList = [{ from: mv.from, to: mv.to, cls: 'book', knight: isKnight }];
                    setStatus('Book: ' + bookMove.name + ' · depth ' + lastDepth);
                } else {
                    panahList = buildPanahFromLines(rd.board, lines, obs, repertoire);
                }
            } else {
                panahList = buildPanahFromLines(rd.board, lines, obs, repertoire);
            }

            // V6.4.2: manual → render sekali di akhir. auto → sudah dirender via onUpdate, tapi render final tetap untuk konsistensi.
            // Saat giliran musuh: hanya render jika ada badge (classification), panah tetap (tidak update arrows).
            if (isMyTurn || badgeInfo) {
                ovRender(rd.el, rd.flipped, panahList, badgeInfo, computeThreats(rd.board, obs.turn));
            } else if (isAutoTurn) {
                // Auto & giliran musuh: jangan render panah baru, hanya badge
                ovRender(rd.el, rd.flipped, [], badgeInfo, []);
            }
            refreshUI();

            lastBoardSaved = rd.board.slice();
            lastBestForPrev = res.best;
            lastLinesForPrev = lines;

            if (!isAutoTurn) {
                setStatus('Manual: ' + THINK_NAMES[thinkIdx] + ' · ' + movetime + 'ms · depth ' + lastDepth);
            } else {
                setStatus('Auto-Play: movetime ' + movetime + 'ms · depth ' + lastDepth);
            }

            if (isAutoTurn) {
                let playMove = res.best;
                if (bookMove) {
                    playMove = bookMove.move;
                } else if (humanMode && lines.length > 1) {
                    const cands = lines.slice(0, 4).map(l => ({ move: l.move, cp: l.cp, mate: l.mate }));
                    const elo = eloSetting === 'auto'
                        ? humanEloFor(latestRatings.me || 0, latestRatings.opp || 0)
                        : parseInt(eloSetting, 10);
                    const picked = humanPick(rd.board, cands, elo, meter, Math.random, {});
                    playMove = (lines[picked.index] && lines[picked.index].move) || res.best;
                }
                // Gerakan ambil langkah TERAKHIR (res.best / humanPick terbaru), bukan snapshot awal panah
                const elapsed = Date.now() - startTime;
                const remaining = Math.max(0, delay - elapsed - CLICK_OVERHEAD_MS);
                autoPlayTick(rd, obs, lines, playMove, lastDepth, remaining);
            }
        } catch (e) {
            setStatus('Error: ' + String(e && e.message || e || 'Unknown').slice(0, 100));
            lastSig = '';
        } finally {
            busy = false;
        }
    }

    function tick() {
        if (enabled) { try { tickLoop(); } catch (e) {} }
        setTimeout(tick, 300);
    }

    // =========================================================================
    // 13. INIT
    // =========================================================================
    refreshUI();
    window.addEventListener('pagehide', () => commitOpponentGame(activeOppName));
    setTimeout(tick, 600);
})();
