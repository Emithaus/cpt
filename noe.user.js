// Chess Analyzer V6.0 Ultimate (No-Extension + Repertoire + Adaptive Engine)
// Bookmarklet-ready, tanpa ekstensi. Semua fitur: Opening Repertoire, Adaptive Budget,
// Quick Preview → Deep Refinement, Human-Like Survival, Auto-Play Adaptive Clock.
(function () {
    'use strict';

    if (window.__chessAnalyzerV60Loaded) return;
    window.__chessAnalyzerV60Loaded = true;

    // =========================================================================
    // 0. KOMPATIBILITAS: GM_* -> fetch / localStorage
    // =========================================================================
    const safeJSONParse = (s, d) => { try { return JSON.parse(s); } catch (e) { return d; } };
    const GM_getValue = (k, d) => {
        try {
            const v = localStorage.getItem('ch_' + k);
            return v === null ? d : safeJSONParse(v, d);
        } catch (e) { return d; }
    };
    const GM_setValue = (k, v) => {
        try { localStorage.setItem('ch_' + k, JSON.stringify(v)); } catch (e) {}
    };

    async function gmFetch(url, type) {
        try {
            const r = await fetch(url, { mode: 'cors', credentials: 'omit' });
            if (!r.ok) throw new Error('HTTP ' + r.status);
            return type === 'text' ? await r.text() : await r.arrayBuffer();
        } catch (e) {
            throw new Error('Fetch gagal: ' + (e && e.message || e));
        }
    }

    // =========================================================================
    // 1. KONSTANTA & UTILITAS PAPAN
    // =========================================================================
    const FILES = 'abcdefgh';
    const START_BOARD = 'rnbqkbnrpppppppp................................PPPPPPPPRNBQKBNR'.split('');
    const PIECE_VALUE = { p: 1, n: 3, b: 3, r: 5, q: 9, k: 100 };
    const MATE_SCORE = 30000;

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
    // 3. OPENING REPERTOIRE (dari GAMBIT_DATA sc asli, tapi mini)
    // =========================================================================
    const REPERTOIRE_DATA = [
        // White repertoire
        ["w", "Italian Game", "e2e4 e7e5 g1f3 b8c6 f1c4"],
        ["w", "Ruy Lopez", "e2e4 e7e5 g1f3 b8c6 f1b5"],
        ["w", "London System", "d2d4 d7d5 c1f4"],
        ["w", "Catalan", "d2d4 g8f6 c2c4 e7e6 g2g3"],
        // Black repertoire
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
                const i = tok.indexOf(':');
                out.push({ uci: i >= 0 ? tok.slice(0, i) : tok, kind: i >= 0 ? tok.slice(i + 1) : '' });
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
                const k = KEY(board, turn);
                return built.nameAt.get(k) || '';
            },
            isBook(board, turn) {
                ensure();
                return built.posSet.has(KEY(board, turn));
            },
            stats() {
                ensure();
                return { lines: REPERTOIRE_DATA.length, positions: built ? built.posSet.size : 0 };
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
    // 5. AI PROFIL LAWAN (persistent)
    // =========================================================================
    const OPP_KEY = 'cc_opp_memory_v60';
    let oppMemory = {};
    try { oppMemory = GM_getValue(OPP_KEY, {}) || {}; } catch (e) { oppMemory = {}; }

    function saveOppMemory() {
        try { GM_setValue(OPP_KEY, oppMemory); } catch (e) {}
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
    // 7. TRACKER POSISI
    // =========================================================================
    class PositionTracker {
        reset() {
            this.prev = null; this.turn = null; this.turnGuessed = false;
            this.lost = { K: false, Q: false, k: false, q: false }; this.ep = '-';
        }
        constructor() { this.reset(); }
        observe(board, last, bottom) {
            const atStart = sameBoard(board, START_BOARD);
            if (atStart) { this.reset(); this.turn = 'w'; }
            else if (this.prev && !sameBoard(this.prev, board)) {
                let w = false, b = false;
                for (let i = 0; i < 64; i++) {
                    if (board[i] !== '.' && board[i] !== this.prev[i]) {
                        if (colorOf(board[i]) === 'w') w = true; else b = true;
                    }
                }
                const mover = w === b ? null : (w ? 'w' : 'b');
                if (mover) this.turn = other(mover);
                let changed = 0;
                for (let i = 0; i < 64; i++) if (board[i] !== this.prev[i]) changed++;
                if (changed > 4) this.lost = { K: false, Q: false, k: false, q: false };
            }
            if (last && last.length === 2) {
                const occ = last.filter(i => board[i] !== '.');
                if (occ.length === 1) this.turn = other(colorOf(board[occ[0]]));
            }
            if (!this.turn) { this.turn = bottom || 'w'; this.turnGuessed = true; }
            if (kingAttacked(board, other(this.turn))) {
                if (kingAttacked(board, this.turn)) return null;
                this.turn = other(this.turn);
                this.turnGuessed = true;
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
            return { fen: boardToFen(board, this.turn, rights, this.ep), turn: this.turn, turnGuessed: this.turnGuessed };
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
    // 8. ENGINE STOCKFISH 19 WASM
    // =========================================================================
    const SF_URLS = [
        ['https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://unpkg.com/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm'],
        ['https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.js', 'https://cdn.jsdelivr.net/npm/stockfish@19.0.2/bin/stockfish-19-lite-single.wasm']
    ];

    async function bootStockfish(onStatus) {
        const cacheKey = 'sf19_cache_v60';
        let jsText = null, wasmBuf = null;
        try {
            const cached = GM_getValue(cacheKey, null);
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
                GM_setValue(cacheKey, { js: jsText, wasm: btoa(binStr) });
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
            async analyze(fen, depth = 13, multipv = 4) {
                return new Promise((resolve, reject) => {
                    const lines = new Map();
                    worker.postMessage('setoption name MultiPV value ' + multipv);
                    worker.postMessage('position fen ' + fen);
                    const timer = setTimeout(() => { worker.postMessage('stop'); reject(new Error('Timeout')); }, 15000);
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
                            clearTimeout(timer);
                            lineCb = null;
                            const best = l.split(/\s+/)[1];
                            const list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                            resolve({ best, lines: list });
                        }
                    };
                    lineCb = handler;
                    worker.postMessage('go depth ' + depth);
                });
            },
            async analyzeTime(fen, movetime = 3000, multipv = 4) {
                return new Promise((resolve, reject) => {
                    const lines = new Map();
                    worker.postMessage('setoption name MultiPV value ' + multipv);
                    worker.postMessage('position fen ' + fen);
                    const timer = setTimeout(() => {
                        worker.postMessage('stop');
                        const list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                        if (list.length) resolve({ best: list[0].move, lines: list });
                        else reject(new Error('Timeout without result'));
                    }, movetime + 10000);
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
                            clearTimeout(timer);
                            lineCb = null;
                            const best = l.split(/\s+/)[1];
                            const list = Array.from(lines.values()).sort((a, b) => a.multipv - b.multipv);
                            resolve({ best, lines: list });
                        }
                    };
                    lineCb = handler;
                    worker.postMessage('go depth ' + (depth || 20) + ' movetime ' + movetime);
                });
            }
        };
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
    const THINK_NAMES = ['Deep', 'Normal', 'Fast', 'Instant'];
    const THINK_DEPTHS = [16, 13, 11, 8];

    let enabled = GM_getValue('cc_enabled_v60', true);
    let humanMode = GM_getValue('cc_human_v60', true);
    let eloSetting = GM_getValue('cc_elo_v60', 'auto');
    let thinkIdx = GM_getValue('cc_think_v60', 1);
    let autoPlayOn = GM_getValue('cc_autoplay_v60', false);
    let autoPlayAcknowledged = GM_getValue('cc_autoplay_ack_v60', false);
    let repertoire = GM_getValue('cc_repertoire_v60', { white: 'Italian Game', black: 'Sicilian Defense' });
    let panelOpen = false;
    let btnPos = GM_getValue('cc_btn_pos_v60', { x: null, y: 14 });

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
    panelHeader.textContent = '⚙️ Pengaturan · V6.0 Ultimate';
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

    const uiRow4 = document.createElement('div');
    uiRow4.style.cssText = 'display:flex;align-items:center;gap:6px;';
    const uiThink = document.createElement('button');
    uiThink.style.cssText = 'all:unset;cursor:pointer;padding:3px 8px;border-radius:6px;font-weight:700;font-size:11px;background:#323a4d;color:#fff;flex:1;text-align:center;';
    uiRow4.appendChild(uiThink);
    panel.appendChild(uiRow4);

    const uiRowAuto = document.createElement('div');
    uiRowAuto.style.cssText = 'display:flex;align-items:center;gap:6px;';
    const uiAutoPlay = document.createElement('button');
    uiAutoPlay.style.cssText = 'all:unset;cursor:pointer;padding:4px 10px;border-radius:6px;font-weight:700;font-size:11px;background:#323a4d;color:#fff;flex:1;text-align:center;';
    uiRowAuto.appendChild(uiAutoPlay);
    panel.appendChild(uiRowAuto);

    const uiRowRep = document.createElement('div');
    uiRowRep.style.cssText = 'display:flex;flex-direction:column;gap:4px;font-size:11px;';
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
    uiRowRep.appendChild(uiRepWhite);
    uiRowRep.appendChild(uiRepBlack);
    panel.appendChild(uiRowRep);

    const uiAutoInfo = document.createElement('div');
    uiAutoInfo.style.cssText = 'font-size:10px;color:#ffb3b3;opacity:.9;';
    uiAutoInfo.textContent = 'Auto-Play adaptif clock: >60s natural, 40-60s max 2.5s, 30-40s max 1.5s, 20-30s max 0.5s, ≤20s 50ms';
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
    uiModeNote.textContent = 'V6.0: Repertoire + Adaptive Budget + Human-Like Survival + Quick→Deep';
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
            try { GM_setValue('cc_btn_pos_v60', btnPos); } catch (err) {}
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
        uiThink.textContent = 'Respon: ' + THINK_NAMES[thinkIdx];
        if (humanMode) {
            const mean = meter.n ? meter.mean().toFixed(1) : '-';
            uiHL.textContent = 'Akurasi: ' + mean + '% (target ' + meter.target.toFixed(0) + '%) · langkah: ' + meter.n + (lastMode ? ' · mode: ' + lastMode : '');
        } else {
            uiHL.textContent = 'Human-Like OFF — memakai langkah engine murni';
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
        GM_setValue('cc_enabled_v60', enabled);
        if (!enabled) { ovClear(); lastSig = ''; }
        else { lastSig = ''; }
        refreshUI();
    });
    uiHuman.addEventListener('click', () => {
        humanMode = !humanMode;
        GM_setValue('cc_human_v60', humanMode);
        refreshUI();
        if (enabled) lastSig = '';
    });
    uiElo.addEventListener('change', () => {
        eloSetting = uiElo.value;
        GM_setValue('cc_elo_v60', eloSetting);
        if (enabled) lastSig = '';
    });
    uiThink.addEventListener('click', () => {
        thinkIdx = (thinkIdx + 1) % THINK_NAMES.length;
        GM_setValue('cc_think_v60', thinkIdx);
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
            GM_setValue('cc_autoplay_ack_v60', true);
        }
        autoPlayOn = !autoPlayOn;
        GM_setValue('cc_autoplay_v60', autoPlayOn);
        refreshAutoPlayBtn();
        autoPlayLastSig = '';
        if (autoPlayOn) setStatus('Auto-Play ON — menunggu giliran');
        else setStatus('Auto-Play OFF');
    });
    uiRepWhite.addEventListener('change', () => {
        repertoire = { white: uiRepWhite.value, black: uiRepBlack.value };
        GM_setValue('cc_repertoire_v60', repertoire);
        if (enabled) lastSig = '';
    });
    uiRepBlack.addEventListener('change', () => {
        repertoire = { white: uiRepWhite.value, black: uiRepBlack.value };
        GM_setValue('cc_repertoire_v60', repertoire);
        if (enabled) lastSig = '';
    });

    // =========================================================================
    // 11. ADAPTIVE ENGINE BUDGET
    // =========================================================================
    function computeAdaptiveDepth(lines, clockSec, delay, humanMode) {
        const bestWin = winPct(lineScore(lines[0]));
        let baseDepth;
        if (bestWin >= 90) baseDepth = 8;
        else if (bestWin >= 70) baseDepth = 10;
        else if (bestWin >= 55) baseDepth = 12;
        else if (bestWin >= 45) baseDepth = 14;
        else if (bestWin >= 30) baseDepth = 14;
        else if (bestWin >= 10) baseDepth = 16;
        else baseDepth = 16;

        let clockMult = 1.0;
        if (clockSec > 300) clockMult = 1.0;
        else if (clockSec > 120) clockMult = 0.8;
        else if (clockSec > 60) clockMult = 0.6;
        else if (clockSec > 30) clockMult = 0.4;
        else if (clockSec > 10) clockMult = 0.25;
        else clockMult = 0.15;

        let depth = Math.round(baseDepth * clockMult);

        let delayCap;
        if (delay > 3000) delayCap = 16;
        else if (delay > 1000) delayCap = 14;
        else if (delay > 500) delayCap = 12;
        else if (delay > 200) delayCap = 10;
        else delayCap = 8;

        depth = Math.min(depth, delayCap);
        if (!humanMode) depth = Math.min(18, depth + 2);
        depth = Math.max(6, depth);
        return depth;
    }

    function computeBudget(delayMs) {
        const overhead = 100;
        const margin = Math.min(200, delayMs * 0.2);
        return Math.max(50, delayMs - overhead - margin);
    }

    async function iterativeAnalyze(fen, maxDepth, budgetMs, multipv) {
        let best = null;
        let depth = 6;
        const startTime = Date.now();
        while (depth <= maxDepth) {
            const elapsed = Date.now() - startTime;
            if (elapsed > budgetMs * 0.8) break;
            const remaining = budgetMs - elapsed;
            try {
                const res = await engine.analyze(fen, depth, multipv);
                best = res;
                depth += 2;
            } catch (e) { break; }
        }
        return best;
    }

    // =========================================================================
    // 12. AUTO-PLAY: adaptive clock delay
    // =========================================================================
    let autoPlayBusy = false;
    let autoPlayLastSig = '';

    function naturalDelay(lines, clockSec) {
        let base = 1500;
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
            if (cs > 60) { /* natural */ }
            else if (cs >= 40) delay = Math.min(delay, 2500);
            else if (cs >= 30) delay = Math.min(delay, 1500);
            else if (cs >= 20) delay = Math.min(delay, 500);
            else delay = 50;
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

    async function autoPlayTick(rd, obs, lines, moveUci) {
        if (!autoPlayOn) return;
        if (autoPlayBusy) return;
        if (!rd || !obs || !lines || !moveUci) return;
        if (obs.turn !== rd.bottom) return;
        if (obs.turnGuessed) return;

        const sig = rd.board.join('') + obs.turn;
        if (sig === autoPlayLastSig) return;
        autoPlayLastSig = sig;
        autoPlayBusy = true;

        try {
            const clockSec = readClock(rd);
            const delay = naturalDelay(lines, clockSec);
            const budget = computeBudget(delay);
            const adaptiveDepth = computeAdaptiveDepth(lines, clockSec, delay, humanMode);

            setStatus('Auto-Play: depth ' + adaptiveDepth + ' budget ' + budget + 'ms delay ' + delay + 'ms');
            await new Promise(r => setTimeout(r, delay));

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
    // 13. LOOP ANALISIS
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
        const cls = classifyMoveSingle(boardBefore, playedUci, bestUci, lines, opts);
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
            const depth = THINK_DEPTHS[thinkIdx] || 13;
            const res = await engine.analyze(obs.fen, depth, 4);
            const lines = res.lines;
            if (!lines.length) {
                const isMate = kingAttacked(rd.board, obs.turn);
                setStatus(isMate ? 'Skakmat!' : 'Stalemate / tidak ada langkah legal');
                return;
            }

            let badgeInfo = null;
            if (lastBoardSaved && !sameBoard(lastBoardSaved, rd.board) && lastBestForPrev) {
                const played = inferMove(lastBoardSaved, rd.board);
                if (played) {
                    const mv = parseUci(played);
                    if (mv) {
                        const mySide = obs.turn === 'w' ? 'b' : 'w';
                        const cls = classifyMoveFull(lastBoardSaved, played, lastBestForPrev, lastLinesForPrev, {
                            mySide, isBook: false
                        });
                        badgeInfo = { to: mv.to, cls };
                        const mover = colorOf(lastBoardSaved[mv.from]);
                        if (mover === mySide && lastLinesForPrev) {
                            const l0 = lastLinesForPrev[0];
                            const playedLine = lastLinesForPrev.find(l => l.move === played);
                            if (l0 && playedLine) {
                                const loss = Math.max(0, winPct(lineScore(l0)) - winPct(lineScore(playedLine)));
                                meter.add(moveAccuracy(loss));
                            }
                        }
                        refreshUI();
                    }
                }
            }

            // Cek book dulu
            let bookMove = null;
            const repBook = gambits.candidates(rd.board, obs.turn, 2, obs.turn === 'w' ? repertoire.white : repertoire.black);
            if (repBook.length > 0) {
                // Pilih acak untuk variasi
                bookMove = repBook[Math.floor(Math.random() * repBook.length)];
            }

            let panahList;
            if (bookMove) {
                // Book move tersedia — pakai book
                const mv = parseUci(bookMove.move);
                if (mv) {
                    const isKnight = rd.board[mv.from] === 'N' || rd.board[mv.from] === 'n';
                    panahList = [{ from: mv.from, to: mv.to, cls: 'book', knight: isKnight }];
                    setStatus('Book: ' + bookMove.name);
                } else {
                    panahList = buildPanahFromLines(rd.board, lines, obs, repertoire);
                }
            } else {
                panahList = buildPanahFromLines(rd.board, lines, obs, repertoire);
            }

            const threats = computeThreats(rd.board, obs.turn);
            ovRender(rd.el, rd.flipped, panahList, badgeInfo, threats);
            refreshUI();

            lastBoardSaved = rd.board.slice();
            lastBestForPrev = res.best;
            lastLinesForPrev = lines;

            setStatus('Siap');

            if (autoPlayOn && obs.turn === rd.bottom && !obs.turnGuessed) {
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
                autoPlayTick(rd, obs, lines, playMove);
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
    // 14. INIT
    // =========================================================================
    refreshUI();
    window.addEventListener('pagehide', () => commitOpponentGame(activeOppName));
    setTimeout(tick, 600);
})();