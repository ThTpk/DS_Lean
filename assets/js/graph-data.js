// ข้อมูลแบบฝึกหัดบท "Graph Theory" (เขียนบทพิสูจน์ด้วย Lean 4)
// โครงสร้างข้อมูลเหมือนบทที่ 3 (ดูคำอธิบายฟิลด์ใน proofs-data.js)
(function () {
  const R = String.raw;

  const preludes = {
    graphs: R`-- กราฟตัวอย่างที่ใช้ในบทนี้ (ไม่ต้องแก้ส่วนนี้)
/-- กราฟเส้นทาง P₄: 0 — 1 — 2 — 3 -/
def P4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b => b.val = a.val + 1)
instance : DecidableRel P4.Adj := by unfold P4; infer_instance

/-- กราฟวัฏจักร C₄: 0 — 1 — 2 — 3 — 0 -/
def C4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b => b.val = (a.val + 1) % 4)
instance : DecidableRel C4.Adj := by unfold C4; infer_instance`
  };

  const G = ["graphs"];

  const sections = [
    // ───────────────────────────── BASICS ─────────────────────────────
    {
      id: "basics",
      name: "Graph Terminology",
      th: "นิยามและศัพท์พื้นฐานของกราฟ",
      idea: "กราฟ G = (V, E) ประกอบด้วยเซตจุดยอด V และเซตเส้นเชื่อม E ซึ่งแต่ละเส้นเชื่อมจุดยอดสองจุด กราฟเชิงเดียว (simple graph) ไม่มีวงวน (loop) และไม่มีเส้นเชื่อมซ้ำ ใน Mathlib กราฟเชิงเดียวคือ SimpleGraph V ซึ่งกำหนดด้วยความสัมพันธ์ประชิด G.Adj ที่สมมาตรและไม่สะท้อน ดีกรีของจุดยอด v คือจำนวนจุดยอดที่ประชิดกับ v",
      form: R`$$\deg(v) = |\{u \in V : u \sim v\}|, \qquad u \sim v \Rightarrow v \sim u, \qquad v \not\sim v$$`,
      leanPattern: "G.Adj a b · G.degree v · simp [P4] ตรวจการประชิด · decide นับดีกรีของกราฟเล็ก",
      example: {
        title: "ตัวอย่าง: จุดยอดประชิดในกราฟเส้นทาง",
        statement: R`ในกราฟเส้นทาง $P_4$: $0 - 1 - 2 - 3$ จุดยอด 0 กับ 1 ประชิดกัน`,
        paper: [R`$P_4$ มีเส้นเชื่อม $\{0,1\}, \{1,2\}, \{2,3\}$ ซึ่งมี $\{0, 1\}$ อยู่ด้วย ∎`],
        prelude: G,
        lean: R`theorem p4_adj_01 : P4.Adj 0 1 := by
  -- simp เปิดนิยามของ P4 แล้วตรวจเงื่อนไข b = a + 1 (หรือกลับกัน)
  simp [P4]`
      },
      exercises: [
        {
          id: "gr-b1", source: "extra",
          title: "จุดยอดที่ไม่ประชิด",
          statement: R`ใน $P_4$ จุดยอด 0 กับ 2 ไม่ประชิดกัน`,
          prelude: G,
          lean: R`theorem p4_not_adj_02 : ¬ P4.Adj 0 2 := by
  sorry`,
          solution: R`  simp [P4]`,
          paper: [R`เส้นเชื่อมของ $P_4$ มีแค่ $\{0,1\}, \{1,2\}, \{2,3\}$ ไม่มี $\{0, 2\}$ ∎`],
          hints: ["ดูนิยามของ P4"],
          leanHints: ["simp [P4] ใช้ได้เหมือนตัวอย่าง"]
        },
        {
          id: "gr-b2", source: "slide",
          title: "กราฟไม่มีทิศทาง",
          statement: R`ในกราฟเชิงเดียว ถ้า $a$ ประชิด $b$ แล้ว $b$ ประชิด $a$`,
          lean: R`theorem adj_symm' {V : Type*} (G : SimpleGraph V) (a b : V) (h : G.Adj a b) : G.Adj b a := by
  sorry`,
          solution: R`  exact h.symm`,
          paper: [R`เส้นเชื่อมของกราฟไม่มีทิศทางเป็นเซต $\{a, b\} = \{b, a\}$ ∎`],
          hints: ["เส้นเชื่อม {a, b} ไม่มีทิศทาง"],
          leanHints: ["G.Adj สมมาตรตามนิยาม: h.symm"]
        },
        {
          id: "gr-b3", source: "slide",
          title: "กราฟเชิงเดียวไม่มีวงวน",
          statement: R`ในกราฟเชิงเดียว ไม่มีจุดยอดที่ประชิดกับตัวเอง`,
          lean: R`theorem no_loop {V : Type*} (G : SimpleGraph V) (a : V) : ¬ G.Adj a a := by
  sorry`,
          solution: R`  exact G.irrefl`,
          paper: [R`นิยามกราฟเชิงเดียว: ไม่มี loop ∎`],
          hints: ["นิยามของ simple graph"],
          leanHints: ["G.irrefl : ¬ G.Adj a a"]
        },
        {
          id: "gr-b4", source: "extra",
          title: "ดีกรีใน P₄",
          statement: R`ใน $P_4$ จุดยอด 1 มีดีกรี 2`,
          prelude: G,
          lean: R`theorem p4_degree_1 : P4.degree 1 = 2 := by
  sorry`,
          solution: R`  decide`,
          paper: [R`จุดยอด 1 ประชิดกับ 0 และ 2 จึง $\deg(1) = 2$ ∎`],
          hints: ["1 ประชิดกับใครบ้าง"],
          leanHints: ["กราฟมีจุดยอดจำกัด decide นับให้ได้"]
        },
        {
          id: "gr-b5", source: "extra",
          title: "ดีกรีน้อยกว่าจำนวนจุดยอด",
          statement: R`ในกราฟเชิงเดียวที่มี $n$ จุดยอด จุดยอดใด ๆ มีดีกรีน้อยกว่า $n$ ดังนั้นกราฟ 4 จุดยอดไม่มีจุดยอดที่มีดีกรี 4`,
          lean: R`theorem no_degree_four {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Fintype.card V = 4) (v : V) : G.degree v ≠ 4 := by
  sorry`,
          solution: R`  have := G.degree_lt_card_verts v
  omega`,
          paper: [
            R`$v$ ประชิดได้เฉพาะจุดยอดอื่น (ไม่มีวงวน ไม่มีเส้นซ้ำ) จึง $\deg(v) \le n - 1 < n$`,
            R`เมื่อ $n = 4$: $\deg(v) \le 3 \neq 4$ ∎`
          ],
          hints: ["v ประชิดตัวเองไม่ได้ และประชิดแต่ละจุดได้ครั้งเดียว"],
          leanHints: ["G.degree_lt_card_verts v : G.degree v < Fintype.card V", "แล้ว omega"]
        }
      ]
    },

    // ───────────────────────────── HANDSHAKING ─────────────────────────────
    {
      id: "handshake",
      name: "The Handshaking Theorem",
      th: "ทฤษฎีบทการจับมือ",
      idea: "แต่ละเส้นเชื่อมมีปลายสองข้าง จึงถูกนับในดีกรีของจุดยอดสองครั้ง ผลบวกดีกรีทั้งหมดจึงเท่ากับสองเท่าของจำนวนเส้นเชื่อม ผลที่ตามมา: ผลบวกดีกรีเป็นเลขคู่เสมอ และจำนวนจุดยอดที่มีดีกรีคี่เป็นเลขคู่ ใช้ตรวจว่าลำดับดีกรีที่โจทย์ให้มาเป็นไปได้หรือไม่",
      form: R`$$\sum_{v \in V} \deg(v) = 2|E|$$`,
      leanPattern: "have h := G.sum_degrees_eq_twice_card_edges → simp only [hd, Finset.sum_const, …] at h → omega",
      example: {
        title: "ทฤษฎีบทการจับมือใน Mathlib",
        statement: R`สำหรับกราฟเชิงเดียวจำกัดใด ๆ $\sum_v \deg(v) = 2|E|$`,
        paper: [
          R`นับคู่ (จุดยอด, เส้นเชื่อมที่ติดกับจุดยอดนั้น) สองแบบ`,
          R`นับตามจุดยอด: $\sum_v \deg(v)$ · นับตามเส้นเชื่อม: แต่ละเส้นมีปลาย 2 ข้าง ได้ $2|E|$ ∎`
        ],
        lean: R`theorem handshake {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∑ v, G.degree v = 2 * G.edgeFinset.card := by
  -- G.edgeFinset คือเซตของเส้นเชื่อม
  exact G.sum_degrees_eq_twice_card_edges`
      },
      exercises: [
        {
          id: "gr-h1", source: "slide",
          title: "ผลบวกดีกรีเป็นคี่ไม่ได้",
          statement: R`ไม่มีกราฟใดที่ผลบวกดีกรีเท่ากับ 15`,
          lean: R`theorem sum_degree_not_15 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∑ v, G.degree v = 15) : False := by
  sorry`,
          solution: R`  have := G.sum_degrees_eq_twice_card_edges
  omega`,
          paper: [R`ผลบวกดีกรี $= 2|E|$ เป็นเลขคู่เสมอ แต่ 15 เป็นเลขคี่ ขัดแย้ง ∎`],
          hints: ["ใช้ทฤษฎีบทการจับมือ"],
          leanHints: ["have := G.sum_degrees_eq_twice_card_edges", "omega รู้ว่า 15 = 2 * k เป็นไปไม่ได้"]
        },
        {
          id: "gr-h2", source: "slide",
          title: "หาจำนวนเส้นเชื่อมจากดีกรี",
          statement: R`กราฟมี 10 จุดยอด แต่ละจุดยอดมีดีกรี 3 กราฟนี้มีเส้นเชื่อมกี่เส้น`,
          lean: R`theorem edges_of_cubic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Fintype.card V = 10) (hd : ∀ v, G.degree v = 3) :
    G.edgeFinset.card = 15 := by
  sorry`,
          solution: R`  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at h
  omega`,
          paper: [R`$$\begin{aligned}\sum \deg(v) &= 10 \times 3 \\ &= 30 \\ &= 2|E|\end{aligned}$$ จึง $|E| = 15$ ∎`],
          hints: ["ผลบวกดีกรี = 10 × 3"],
          leanHints: [
            "have h := G.sum_degrees_eq_twice_card_edges",
            "simp only [hd, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at h ทำให้ h : 10 * 3 = 2 * |E|",
            "omega"
          ]
        },
        {
          id: "gr-h3", source: "slide",
          title: "ลำดับดีกรีที่เป็นไปไม่ได้",
          statement: R`ไม่มีกราฟ 5 จุดยอดที่ทุกจุดยอดมีดีกรี 3`,
          lean: R`theorem no_cubic_on_five {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : Fintype.card V = 5) (hd : ∀ v, G.degree v = 3) : False := by
  sorry`,
          solution: R`  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at h
  omega`,
          paper: [R`ผลบวกดีกรี $$\begin{aligned} &= 5 \times 3 \\ &= 15\end{aligned}$$ เป็นเลขคี่ ขัดกับทฤษฎีบทการจับมือ ∎`],
          hints: ["ผลบวกดีกรีเป็นเท่าไร"],
          leanHints: ["รูปแบบเดียวกับข้อก่อนหน้า"]
        },
        {
          id: "gr-h4", source: "slide",
          title: "จำนวนจุดยอดดีกรีคี่เป็นเลขคู่",
          statement: R`ในกราฟใด ๆ จำนวนจุดยอดที่มีดีกรีคี่เป็นเลขคู่`,
          lean: R`theorem even_odd_vertices {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Even (Finset.univ.filter (fun v => Odd (G.degree v))).card := by
  sorry`,
          solution: R`  exact G.even_card_odd_degree_vertices`,
          paper: [
            R`แยกผลบวกดีกรี: $\sum_{\deg \text{ คู่}} \deg(v) + \sum_{\deg \text{ คี่}} \deg(v) = 2|E|$`,
            R`ผลบวกแรกเป็นเลขคู่ จึงผลบวกที่สองเป็นเลขคู่ ผลบวกของเลขคี่ $k$ จำนวนเป็นเลขคู่ได้ก็ต่อเมื่อ $k$ เป็นเลขคู่ ∎`
          ],
          hints: ["แยกจุดยอดดีกรีคู่ / คี่ ในผลบวกดีกรี", "ผลบวกของเลขคี่ k ตัวเป็นคู่เมื่อใด"],
          leanHints: ["ลอง exact? — ทฤษฎีบทชื่อ G.even_card_odd_degree_vertices"]
        },
        {
          id: "gr-h5", source: "extra",
          title: "นับเส้นเชื่อมของ C₄",
          statement: R`กราฟวัฏจักร $C_4$ มีเส้นเชื่อม 4 เส้น และทุกจุดยอดมีดีกรี 2`,
          prelude: G,
          lean: R`theorem c4_facts : C4.edgeFinset.card = 4 ∧ ∀ v : Fin 4, C4.degree v = 2 := by
  sorry`,
          solution: R`  constructor
  · decide
  · decide`,
          paper: [R`เส้นเชื่อม $\{0,1\}, \{1,2\}, \{2,3\}, \{3,0\}$ แต่ละจุดยอดอยู่ใน 2 เส้น ตรวจได้ $4 \times 2 = 2 \times 4$ ∎`],
          hints: ["เขียนเส้นเชื่อมออกมาทั้งหมด"],
          leanHints: ["constructor แล้ว decide ทั้งสองส่วน"]
        }
      ]
    },

    // ───────────────────────────── SPECIAL GRAPHS ─────────────────────────────
    {
      id: "special",
      name: "Special Graphs",
      th: "กราฟพิเศษ",
      idea: "กราฟบริบูรณ์ Kₙ มีเส้นเชื่อมระหว่างทุกคู่ของจุดยอด จึงมีเส้นเชื่อม C(n, 2) เส้นและทุกจุดยอดมีดีกรี n − 1 กราฟวัฏจักร Cₙ มีทุกจุดยอดดีกรี 2 กราฟปกติดีกรี k (k-regular) คือกราฟที่ทุกจุดยอดมีดีกรี k ใน Mathlib Kₙ คือ (⊤ : SimpleGraph (Fin n))",
      form: R`$$|E(K_n)| = \binom{n}{2} = \frac{n(n-1)}{2}, \qquad \deg_{K_n}(v) = n - 1$$`,
      leanPattern: "SimpleGraph.card_edgeFinset_top_eq_card_choose_two · simp สำหรับดีกรีใน ⊤ · decide สำหรับกราฟเล็ก",
      example: {
        title: "ตัวอย่าง: K₅ มีเส้นเชื่อม 10 เส้น",
        statement: R`กราฟบริบูรณ์ $K_5$ มีเส้นเชื่อมกี่เส้น`,
        paper: [R`ทุกคู่ของจุดยอดมีเส้นเชื่อม: $\binom{5}{2} = 10$ เส้น ∎`],
        lean: R`theorem k5_edges : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  -- เหลือ Nat.choose 5 2 = 10
  rfl`
      },
      exercises: [
        {
          id: "gr-s1", source: "slide",
          title: "จำนวนเส้นเชื่อมของ Kₙ",
          statement: R`$|E(K_n)| = \binom{n}{2}$`,
          lean: R`theorem kn_edges (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
  sorry`,
          solution: R`  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]`,
          paper: [R`เส้นเชื่อมของ $K_n$ คือเซตย่อยขนาด 2 ของ $V$ ทั้งหมด จึงมี $\binom{n}{2}$ เส้น (บทที่ 5) ∎`],
          hints: ["เส้นเชื่อม = เซตย่อยขนาด 2"],
          leanHints: ["SimpleGraph.card_edgeFinset_top_eq_card_choose_two", "Fintype.card_fin : Fintype.card (Fin n) = n"]
        },
        {
          id: "gr-s2", source: "slide",
          title: "ดีกรีใน Kₙ",
          statement: R`ทุกจุดยอดของ $K_n$ มีดีกรี $n - 1$`,
          lean: R`theorem kn_degree (n : ℕ) (v : Fin n) : (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  sorry`,
          solution: R`  simp`,
          paper: [R`$v$ ประชิดกับทุกจุดยอดยกเว้นตัวเอง: $n - 1$ จุด ∎`],
          hints: ["v ประชิดกับใครบ้าง"],
          leanHints: ["simp รู้จักดีกรีของกราฟบริบูรณ์"]
        },
        {
          id: "gr-s3", source: "extra",
          title: "นับเส้นเชื่อมของ Kₙ ด้วยการจับมือ",
          statement: R`ใช้ทฤษฎีบทการจับมือแสดงว่า $n(n - 1) = 2|E(K_n)|$`,
          lean: R`theorem kn_handshake (n : ℕ) : n * (n - 1) = 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
  sorry`,
          solution: R`  have h := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
  have hd : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by simp
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  linarith`,
          paper: [
            R`ทุกจุดยอดของ $K_n$ มีดีกรี $n - 1$ จึง $\sum \deg(v) = n(n-1)$`,
            R`ทฤษฎีบทการจับมือ: $n(n - 1) = 2|E|$ (ได้ $|E| = n(n-1)/2$ ตรงกับ $\binom{n}{2}$) ∎`
          ],
          hints: ["ใช้ผลจากข้อก่อนหน้า (ดีกรี n − 1)", "แล้วใช้ทฤษฎีบทการจับมือ"],
          leanHints: [
            "have hd : ∀ v, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by simp",
            "simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h",
            "linarith"
          ]
        },
        {
          id: "gr-s4", source: "extra",
          title: "ผลบวกดีกรีของ K₄",
          statement: R`$\sum_{v} \deg_{K_4}(v) = 12$`,
          lean: R`theorem k4_degree_sum : ∑ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 12 := by
  sorry`,
          solution: R`  decide`,
          paper: [R`4 จุดยอด ดีกรี 3 ทุกจุด: $$\begin{aligned}4 \times 3 &= 12 \\ &= 2 \times \binom{4}{2}\end{aligned}$$ ∎`],
          hints: ["ดีกรีของแต่ละจุดยอดใน K₄"],
          leanHints: ["decide"]
        }
      ]
    },

    // ───────────────────────────── CONNECTIVITY & COLORING ─────────────────────────────
    {
      id: "connect",
      name: "Paths, Connectivity and Coloring",
      th: "แนวเดิน ความเชื่อมโยง และการระบายสี",
      idea: "แนวเดิน (walk) จาก u ไป v คือลำดับจุดยอดที่จุดติดกันประชิดกัน ความยาวคือจำนวนเส้นเชื่อมที่เดิน กราฟเชื่อมโยง (connected) เมื่อทุกคู่จุดยอดมีแนวเดินถึงกัน การระบายสี (coloring) คือการให้สีจุดยอดโดยจุดที่ประชิดกันต้องต่างสี กราฟที่ระบาย 2 สีได้คือกราฟสองส่วน (bipartite)",
      form: R`$$\text{Connected: } \forall u, v,\; u \leadsto v \qquad \text{2-colorable: } \exists c : V \to \{0, 1\},\; u \sim v \Rightarrow c(u) \ne c(v)$$`,
      leanPattern: "h.reachable · Reachable.trans · Walk.cons h p · decide สำหรับการระบายสีของกราฟเล็ก",
      example: {
        title: "ตัวอย่าง: แนวเดินยาว 3 ใน P₄",
        statement: R`ใน $P_4$ มีแนวเดินจาก 0 ไป 3 ที่ยาว 3`,
        paper: [R`แนวเดิน $0 \to 1 \to 2 \to 3$ ผ่านเส้นเชื่อม 3 เส้น ∎`],
        prelude: G,
        lean: R`theorem p4_walk : ∃ p : P4.Walk 0 3, p.length = 3 := by
  have h01 : P4.Adj 0 1 := by simp [P4]
  have h12 : P4.Adj 1 2 := by simp [P4]
  have h23 : P4.Adj 2 3 := by simp [P4]
  -- Walk.cons h p : เดินผ่านเส้น h แล้วเดินต่อตาม p
  exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
    (SimpleGraph.Walk.cons h23 SimpleGraph.Walk.nil)), rfl⟩`
      },
      exercises: [
        {
          id: "gr-c1", source: "extra",
          title: "เดินจาก 0 ถึง 3",
          statement: R`ใน $P_4$ จุดยอด 3 เดินถึงได้จากจุดยอด 0`,
          prelude: G,
          lean: R`theorem p4_reach : P4.Reachable 0 3 := by
  sorry`,
          solution: R`  have h01 : P4.Adj 0 1 := by simp [P4]
  have h12 : P4.Adj 1 2 := by simp [P4]
  have h23 : P4.Adj 2 3 := by simp [P4]
  exact (h01.reachable.trans h12.reachable).trans h23.reachable`,
          paper: [R`$0 \sim 1$, $1 \sim 2$, $2 \sim 3$ ต่อกันได้แนวเดิน $0 \to 1 \to 2 \to 3$ ∎`],
          hints: ["การเดินถึงกันมีสมบัติถ่ายทอด"],
          leanHints: ["h.reachable : เส้นเชื่อมทำให้เดินถึงกัน", "Reachable.trans ต่อการเดินสองช่วง"]
        },
        {
          id: "gr-c2", source: "slide",
          title: "P₄ เป็นกราฟเชื่อมโยง",
          statement: R`กราฟเส้นทาง $P_4$ เป็นกราฟเชื่อมโยง`,
          prelude: G,
          lean: R`theorem p4_connected : P4.Connected := by
  sorry`,
          solution: R`  have h01 : P4.Adj 0 1 := by simp [P4]
  have h12 : P4.Adj 1 2 := by simp [P4]
  have h23 : P4.Adj 2 3 := by simp [P4]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable`,
          paper: [
            R`พอแสดงว่าทุกจุดยอดเดินถึงได้จาก 0 (เพราะ $u \leadsto 0 \leadsto v$)`,
            R`จาก 0 ถึง 0, 1, 2, 3 ได้ตามแนว $0 \to 1 \to 2 \to 3$ ∎`
          ],
          hints: ["เลือกจุดยอดศูนย์กลางหนึ่งจุด แล้วแสดงว่าทุกจุดเดินถึงจากจุดนั้น"],
          leanHints: [
            "rw [SimpleGraph.connected_iff_exists_forall_reachable] ได้เป้าหมาย ∃ v, ∀ w, Reachable v w",
            "refine ⟨0, fun v => ?_⟩ แล้ว fin_cases v แยก 4 กรณี",
            "กรณี 0: SimpleGraph.Reachable.refl _"
          ]
        },
        {
          id: "gr-c3", source: "slide",
          title: "C₄ ระบาย 2 สีได้",
          statement: R`กราฟวัฏจักร $C_4$ ระบาย 2 สีได้ (เป็นกราฟสองส่วน)`,
          prelude: G,
          lean: R`theorem c4_two_colorable : ∃ c : Fin 4 → Bool, ∀ a b, C4.Adj a b → c a ≠ c b := by
  sorry`,
          solution: R`  refine ⟨fun v => v.val % 2 = 0, ?_⟩
  decide`,
          paper: [R`ให้จุดยอดคู่สีหนึ่ง จุดยอดคี่อีกสีหนึ่ง เส้นเชื่อมของ $C_4$ เชื่อมจุดคู่กับจุดคี่เสมอ ∎`],
          hints: ["แบ่งจุดยอดเป็นคู่ / คี่"],
          leanHints: ["refine ⟨fun v => v.val % 2 = 0, ?_⟩ เลือกการระบายสี", "decide ตรวจทุกคู่ a, b"]
        },
        {
          id: "gr-c4", source: "slide",
          title: "K₃ ระบาย 2 สีไม่ได้",
          statement: R`กราฟบริบูรณ์ $K_3$ (สามเหลี่ยม) ระบาย 2 สีไม่ได้`,
          lean: R`theorem k3_not_two_colorable :
    ¬ ∃ c : Fin 3 → Bool, ∀ a b, (⊤ : SimpleGraph (Fin 3)).Adj a b → c a ≠ c b := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`มี 3 จุดยอดแต่มี 2 สี (หลักรังนกพิราบ บทที่ 5) จึงมีสองจุดยอดสีเดียวกัน`,
            R`แต่ใน $K_3$ ทุกคู่ประชิดกัน ขัดแย้ง ∎`
          ],
          hints: ["หลักรังนกพิราบ"],
          leanHints: ["การระบายสีทั้งหมดมี 2³ = 8 แบบ decide ตรวจได้ทุกแบบ"]
        }
      ]
    }
  ];

  const warmup = {
    id: "gr-w1", source: "extra",
    title: "อุ่นเครื่อง: K₃ มีเส้นเชื่อม 3 เส้น",
    statement: R`กราฟบริบูรณ์ $K_3$ มีเส้นเชื่อม 3 เส้น`,
    lean: R`theorem k3_edges : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  sorry`,
    solution: R`  decide`,
    paper: [R`เส้นเชื่อม $\{0,1\}, \{0,2\}, \{1,2\}$ รวม $\binom{3}{2} = 3$ เส้น ∎`],
    hints: ["นับคู่ของจุดยอด"],
    leanHints: ["(⊤ : SimpleGraph (Fin 3)) คือ K₃ และ .edgeFinset.card คือจำนวนเส้นเชื่อม", "decide นับให้"]
  };

  const quiz = [
    { q: R`กราฟมีลำดับดีกรี 3, 3, 3, 3, 2 มีเส้นเชื่อมกี่เส้น`, options: ["6", "7", "14", "เป็นไปไม่ได้"], answer: 1,
      why: R`$$\begin{aligned}\sum \deg &= 14 \\ &= 2|E|\end{aligned}$$ จึง $|E| = 7$` },
    { q: R`ลำดับดีกรี 3, 3, 3, 1 เป็นไปได้หรือไม่ (กราฟเชิงเดียว)`, options: ["ได้", "ไม่ได้"], answer: 1,
      why: R`ผลบวก 10 เป็นคู่ แต่สามจุดดีกรี 3 ใน 4 จุดยอดต้องประชิดทุกจุด ทำให้จุดสุดท้ายดีกรีอย่างน้อย 3 ขัดแย้ง` },
    { q: R`ลำดับดีกรี 3, 2, 2, 2, 2 เป็นไปได้หรือไม่`, options: ["ได้", "ไม่ได้"], answer: 1,
      why: R`ผลบวก 11 เป็นคี่ ขัดกับทฤษฎีบทการจับมือ` },
    { q: R`$K_6$ มีเส้นเชื่อมกี่เส้น`, options: ["6", "12", "15", "30"], answer: 2,
      why: R`$\binom{6}{2} = 15$` },
    { q: R`$K_{3,4}$ (กราฟสองส่วนบริบูรณ์) มีเส้นเชื่อมกี่เส้น`, options: ["7", "12", "21", "6"], answer: 1,
      why: R`ทุกจุดฝั่งหนึ่งเชื่อมกับทุกจุดอีกฝั่ง: $3 \times 4 = 12$` },
    { q: R`กราฟเชื่อมโยงมีวงจรออยเลอร์ (Euler circuit) เมื่อ`, options: ["ทุกจุดยอดดีกรีคู่", "มีจุดยอดดีกรีคี่พอดี 2 จุด", "ทุกจุดยอดดีกรีคี่", "เป็นกราฟบริบูรณ์"], answer: 0,
      why: "เข้าจุดยอดหนึ่งครั้งต้องออกหนึ่งครั้ง จึงต้องใช้เส้นเชื่อมเป็นคู่" },
    { q: R`กราฟเชื่อมโยงมีแนวเดินออยเลอร์ (Euler path) ที่ไม่ใช่วงจร เมื่อ`, options: ["ทุกจุดยอดดีกรีคู่", "มีจุดยอดดีกรีคี่พอดี 2 จุด", "ไม่มีจุดยอดดีกรีคี่", "มีจุดยอดดีกรีคี่ 4 จุด"], answer: 1,
      why: "จุดเริ่มต้นและจุดสิ้นสุดเป็นจุดยอดดีกรีคี่สองจุดนั้น" },
    { q: R`$C_5$ ต้องใช้สีอย่างน้อยกี่สี`, options: ["2", "3", "4", "5"], answer: 1,
      why: "วัฏจักรความยาวคี่ระบาย 2 สีไม่ได้ (สลับสีแล้วจุดสุดท้ายชนกับจุดแรก)" },
    { q: R`ต้นไม้ (tree) ที่มี $n$ จุดยอดมีเส้นเชื่อมกี่เส้น`, options: ["n", "n − 1", "n + 1", "n(n−1)/2"], answer: 1,
      why: "ต้นไม้คือกราฟเชื่อมโยงที่ไม่มีวัฏจักร มีเส้นเชื่อม n − 1 เส้นเสมอ" },
    { q: R`กราฟเชิงเดียวที่มี 7 จุดยอด ดีกรีสูงสุดที่เป็นไปได้คือ`, options: ["7", "6", "14", "21"], answer: 1,
      why: R`ประชิดได้กับจุดยอดอื่นอีก $7 - 1 = 6$ จุด` }
  ];

  const defs = [
    { term: "Simple graph", def: "ไม่มีวงวนและไม่มีเส้นเชื่อมซ้ำ — ใน Lean: <code>SimpleGraph V</code>" },
    { term: "Adjacent", def: "u ∼ v มีเส้นเชื่อมระหว่าง u กับ v — <code>G.Adj u v</code>" },
    { term: "Degree", def: "จำนวนจุดยอดที่ประชิด — <code>G.degree v</code>" },
    { term: "Edge set", def: "<code>G.edgeFinset</code> เซตของเส้นเชื่อม" },
    { term: "Kₙ", def: "กราฟบริบูรณ์ — <code>(⊤ : SimpleGraph (Fin n))</code>" },
    { term: "Walk", def: "ลำดับจุดยอดที่จุดติดกันประชิดกัน — <code>G.Walk u v</code>" },
    { term: "Connected", def: "ทุกคู่จุดยอดเดินถึงกัน — <code>G.Connected</code>" },
    { term: "Bipartite", def: "ระบาย 2 สีได้ (จุดประชิดต่างสี)" }
  ];

  const tactics = [
    ["simp [P4]", "เปิดนิยามกราฟแล้วตรวจการประชิด", "ตรวจว่ามีเส้นเชื่อม"],
    ["decide", "ตรวจทุกกรณีของกราฟเล็ก (นับดีกรี เส้นเชื่อม ระบายสี)", "ไล่ตรวจทุกกรณี"],
    ["G.sum_degrees_eq_twice_card_edges", "∑ deg(v) = 2 |E|", "ทฤษฎีบทการจับมือ"],
    ["simp only [hd, Finset.sum_const, …] at h", "แทนดีกรีในผลบวก", "คำนวณผลบวกดีกรี"],
    ["G.degree_lt_card_verts v", "deg(v) < |V|", "ดีกรีมีขอบเขต"],
    ["h.reachable / Reachable.trans", "เส้นเชื่อมทำให้เดินถึงกัน และต่อการเดิน", "แนวเดิน"],
    ["fin_cases v", "แยกกรณีตามจุดยอดทุกจุดของ Fin n", "พิจารณาทุกจุดยอด"],
    ["omega", "ปิดเป้าหมายจำนวนนับเชิงเส้น เช่น 15 = 2k เป็นไปไม่ได้", "เลขคู่ / คี่"]
  ];

  const symbols = [
    ["\\top", "⊤"], ["\\sum", "∑"], ["\\ne", "≠"], ["\\neg", "¬"], ["\\ex", "∃"], ["\\all", "∀"],
    ["\\<", "⟨"], ["\\>", "⟩"], ["\\.", "·"], ["\\to", "→"]
  ];

  window.CHAPTER_DATA.graph = {
    id: "graph", no: 8, title: "Graph Theory",
    sections, quiz, defs, tactics, warmup, preludes,
    preludeNames: { graphs: "P4, C4" },
    quizTitle: "โจทย์ทฤษฎีกราฟ",
    quizSubtitle: "ทฤษฎีบทการจับมือ กราฟพิเศษ ออยเลอร์ และการระบายสี",
    intro: {
      title: "Lean สำหรับทฤษฎีกราฟ",
      subtitle: "ใช้ SimpleGraph ของ Mathlib",
      lead: R`ถ้ายังไม่เคยใช้ Lean ให้เริ่มที่หน้า <a href="proofs.html#lean">เริ่มต้นกับ Lean ของบทที่ 3</a> ก่อน`,
      symbols,
      tacticsTitle: "คำสั่งและทฤษฎีบทที่ใช้ในบทนี้",
      after: R`<p><b>กราฟตัวอย่างที่ให้ไว้</b> (อยู่ในโค้ดทั้งไฟล์ของข้อที่ใช้): <code>P4</code> กราฟเส้นทาง 0 — 1 — 2 — 3 และ <code>C4</code> กราฟวัฏจักร 0 — 1 — 2 — 3 — 0 บนจุดยอด <code>Fin 4</code> = {0, 1, 2, 3}</p>`
    }
  };
})();
