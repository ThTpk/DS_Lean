// ข้อมูลแบบฝึกหัดบท "Introduction" — ปูพื้น Lean 4 และแนวคิดโครงสร้างไม่ต่อเนื่อง
// โครงสร้างข้อมูลเหมือนบทที่ 3 (ดูคำอธิบายฟิลด์ใน proofs-data.js)
(function () {
  const R = String.raw;

  const sections = [
    // ───────────────────────────── COMPUTE ─────────────────────────────
    {
      id: "compute",
      name: "Lean as a Checker",
      th: "ให้ Lean ตรวจข้อเท็จจริง",
      idea: "ทุกข้อในเว็บนี้คือทฤษฎีบท (theorem) ที่มีชื่อ ข้อความที่ต้องพิสูจน์ (หลัง :) และบทพิสูจน์ (หลัง := by) งานของผู้เรียนคือแทน sorry ด้วยคำสั่ง (tactic) จนไม่มีเป้าหมายเหลือ ข้อเท็จจริงที่เป็นการคำนวณตรง ๆ ปิดได้ด้วยคำสั่งเดียว: rfl (สองข้างเท่ากันตามนิยาม), norm_num (คำนวณตัวเลข) หรือ decide (ไล่ตรวจกรณีที่มีจำกัด)",
      form: R`$$\underbrace{\texttt{theorem name}}_{\text{ชื่อ}} \;:\; \underbrace{2 + 3 = 5}_{\text{ข้อความ}} \;:=\; \underbrace{\texttt{by rfl}}_{\text{บทพิสูจน์}}$$`,
      leanPattern: "rfl · norm_num · decide",
      example: {
        title: "ทฤษฎีบทแรก",
        statement: R`$2 + 3 = 5$`,
        paper: [R`คำนวณตรง ๆ ∎`],
        lean: R`theorem two_plus_three : 2 + 3 = 5 := by
  -- rfl: ทั้งสองข้างคำนวณแล้วได้ค่าเดียวกัน
  rfl`
      },
      exercises: [
        {
          id: "in-c1", source: "extra",
          title: "คูณเลข",
          statement: R`$12 \times 12 = 144$`,
          lean: R`theorem twelve_sq : (12 : ℕ) * 12 = 144 := by
  sorry`,
          solution: R`  norm_num`,
          paper: [R`$12 \times 12 = 144$ ∎`],
          hints: ["คำนวณ"],
          leanHints: ["norm_num (หรือ rfl ก็ได้)", "(12 : ℕ) บอกว่าเป็นจำนวนนับ"]
        },
        {
          id: "in-c2", source: "extra",
          title: "เศษส่วนในจำนวนจริง",
          statement: R`$\dfrac{2}{4} = \dfrac{1}{2}$ ในจำนวนจริง`,
          lean: R`theorem half : (2 : ℝ) / 4 = 1 / 2 := by
  sorry`,
          solution: R`  norm_num`,
          note: "ใน ℕ การหารปัดเศษทิ้ง (2 / 4 = 0) จึงต้องระบุว่าเป็น ℝ — ชนิดของจำนวนมีผลกับความหมาย",
          paper: [R`ตัดทอนด้วย 2: $\frac{2}{4} = \frac{1}{2}$ ∎`],
          hints: ["ทอนเศษส่วน"],
          leanHints: ["norm_num จัดการเศษส่วนได้ แต่ rfl ใช้กับ ℝ ไม่ได้"]
        },
        {
          id: "in-c3", source: "extra",
          title: "การหารลงตัว",
          statement: R`$7 \mid 91$`,
          lean: R`theorem seven_dvd : 7 ∣ 91 := by
  sorry`,
          solution: R`  decide`,
          paper: [R`$91 = 7 \times 13$ ∎`],
          hints: ["91 = 7 × ?"],
          leanHints: ["สัญลักษณ์ ∣ พิมพ์ด้วย \\mid (ไม่ใช่ | บนแป้นพิมพ์)", "decide ตรวจการหารลงตัวของจำนวนเล็กได้"]
        },
        {
          id: "in-c4", source: "extra",
          title: "จำนวนเฉพาะ",
          statement: R`97 เป็นจำนวนเฉพาะ`,
          lean: R`theorem prime_97 : Nat.Prime 97 := by
  sorry`,
          solution: R`  norm_num`,
          paper: [R`$\sqrt{97} < 10$ และ 97 ไม่หารด้วย 2, 3, 5, 7 ลงตัว ∎`],
          hints: ["ตรวจตัวหารที่ไม่เกิน √97"],
          leanHints: ["norm_num รู้จัก Nat.Prime"]
        },
        {
          id: "in-c5", source: "extra",
          title: "นับสมาชิกของเซตจำกัด",
          statement: R`$|\{1, 2, 3\}| = 3$`,
          lean: R`theorem card_three : ({1, 2, 3} : Finset ℕ).card = 3 := by
  sorry`,
          solution: R`  decide`,
          paper: [R`มีสมาชิกต่างกัน 3 ตัว ∎`],
          hints: ["นับ"],
          leanHints: ["Finset คือเซตจำกัด .card คือจำนวนสมาชิก", "decide"]
        }
      ]
    },

    // ───────────────────────────── LOGIC ─────────────────────────────
    {
      id: "logic",
      name: "And, Or, Implies",
      th: "และ หรือ ถ้า…แล้ว",
      idea: "บทพิสูจน์ส่วนใหญ่ประกอบจากตัวเชื่อมทางตรรกะ แต่ละตัวมีวิธีสร้าง (เมื่อเป็นเป้าหมาย) และวิธีใช้ (เมื่อเป็นสมมติฐาน) ของตัวเอง เป้าหมาย p → q: intro hp (สมมติ p) แล้วพิสูจน์ q · เป้าหมาย p ∧ q: constructor แล้วพิสูจน์ทีละข้าง · เป้าหมาย p ∨ q: left หรือ right เลือกข้าง · สมมติฐาน h : p ∧ q: obtain ⟨hp, hq⟩ := h · สมมติฐาน h : p ∨ q: rcases h with hp | hq แยกกรณี",
      form: R`$$\frac{p \quad q}{p \land q} \qquad \frac{p}{p \lor q} \qquad \frac{[p] \;\vdots\; q}{p \to q}$$`,
      leanPattern: "intro · exact · constructor · left / right · obtain ⟨hp, hq⟩ := h · rcases h with hp | hq",
      example: {
        title: "ตัวอย่าง: สร้าง p ∧ q",
        statement: R`ถ้ามี $p$ และ $q$ แล้ว $p \land q$`,
        paper: [R`มีทั้ง $p$ และ $q$ จึงได้ $p \land q$ ∎`],
        lean: R`theorem and_intro' (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor   -- แยกเป้าหมายเป็นสองข้อ: p และ q
  · exact hp    -- ข้อแรก: ใช้ hp
  · exact hq    -- ข้อสอง: ใช้ hq`
      },
      exercises: [
        {
          id: "in-l1", source: "extra",
          title: "สลับข้าง ∧",
          statement: R`$p \land q \to q \land p$`,
          lean: R`theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  sorry`,
          solution: R`  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩`,
          paper: [R`จาก $p \land q$ ได้ทั้ง $p$ และ $q$ แล้วประกอบกลับเป็น $q \land p$ ∎`],
          hints: ["แยก h ออกเป็นสองส่วนก่อน"],
          leanHints: ["obtain ⟨hp, hq⟩ := h", "exact ⟨hq, hp⟩ สร้าง ∧ ได้ในบรรทัดเดียว (แทน constructor)"]
        },
        {
          id: "in-l2", source: "extra",
          title: "สร้าง ∨",
          statement: R`ถ้ามี $p$ แล้ว $p \lor q$`,
          lean: R`theorem or_intro (p q : Prop) (hp : p) : p ∨ q := by
  sorry`,
          solution: R`  left
  exact hp`,
          paper: [R`ข้างซ้ายเป็นจริงก็พอ ∎`],
          hints: ["ต้องการข้างใดข้างหนึ่งเท่านั้น"],
          leanHints: ["left เลือกพิสูจน์ข้างซ้าย", "exact hp"]
        },
        {
          id: "in-l3", source: "extra",
          title: "สมบัติถ่ายทอดของ →",
          statement: R`ถ้า $p \to q$ และ $q \to r$ แล้ว $p \to r$`,
          lean: R`theorem imp_trans' (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := by
  sorry`,
          solution: R`  intro hp
  exact hqr (hpq hp)`,
          paper: [R`สมมติ $p$ จาก $p \to q$ ได้ $q$ จาก $q \to r$ ได้ $r$ ∎`],
          hints: ["สมมติ p แล้วไล่ต่อไปเรื่อย ๆ"],
          leanHints: ["intro hp", "hpq hp : q (ใช้ → เหมือนเรียกฟังก์ชัน)", "exact hqr (hpq hp)"]
        },
        {
          id: "in-l4", source: "extra",
          title: "สลับข้าง ∨",
          statement: R`$p \lor q \to q \lor p$`,
          lean: R`theorem or_swap (p q : Prop) (h : p ∨ q) : q ∨ p := by
  sorry`,
          solution: R`  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq`,
          paper: [
            R`กรณี $p$: ข้างขวาของ $q \lor p$ เป็นจริง`,
            R`กรณี $q$: ข้างซ้ายเป็นจริง ∎`
          ],
          hints: ["แยกกรณีตาม h"],
          leanHints: ["rcases h with hp | hq ได้สองกรณี", "แต่ละกรณีเลือก left / right ให้ถูกข้าง"]
        }
      ]
    },

    // ───────────────────────────── QUANTIFIERS ─────────────────────────────
    {
      id: "quant",
      name: "For All, There Exists",
      th: "ทุกตัว และ มีอย่างน้อยหนึ่งตัว",
      idea: "พิสูจน์ ∀ x, P x: intro x (ให้ x เป็นค่าใด ๆ) แล้วพิสูจน์ P x · พิสูจน์ ∃ x, P x: use a (เสนอค่า a) แล้วพิสูจน์ P a · พิสูจน์ ¬ P: intro h (สมมติ P) แล้วหาข้อขัดแย้ง ตัวอย่างค้าน (counterexample) หนึ่งตัวเพียงพอที่จะหักล้างข้อความ ∀",
      form: R`$$\forall x,\, P(x) \;\;:\;\; \texttt{intro x} \qquad \exists x,\, P(x) \;\;:\;\; \texttt{use a} \qquad \neg P \;\;:\;\; \texttt{intro h} \to \text{False}$$`,
      leanPattern: "intro · use · omega / nlinarith / positivity ปิดอสมการ",
      example: {
        title: "ตัวอย่าง: มีจำนวนนับที่ยกกำลังสองได้ 49",
        statement: R`$\exists n \in \mathbb{N},\; n^2 = 49$`,
        paper: [R`เลือก $n = 7$: $7 \times 7 = 49$ ∎`],
        lean: R`theorem exists_sq_49 : ∃ n : ℕ, n * n = 49 := by
  use 7   -- เสนอ n = 7 แล้ว Lean ตรวจ 7 * 7 = 49 ให้`
      },
      exercises: [
        {
          id: "in-q1", source: "extra",
          title: "∀ แบบง่าย",
          statement: R`$\forall n \in \mathbb{N},\; n + 0 = n$`,
          lean: R`theorem add_zero' : ∀ n : ℕ, n + 0 = n := by
  sorry`,
          solution: R`  intro n
  rfl`,
          paper: [R`ให้ $n$ เป็นจำนวนนับใด ๆ บวกด้วย 0 ได้ค่าเดิม ∎`],
          hints: ["ให้ n เป็นค่าใด ๆ"],
          leanHints: ["intro n", "rfl"]
        },
        {
          id: "in-q2", source: "extra",
          title: "n ≤ n²",
          statement: R`$\forall n \in \mathbb{N},\; n \le n^2$`,
          lean: R`theorem le_sq : ∀ n : ℕ, n ≤ n * n := by
  sorry`,
          solution: R`  intro n
  nlinarith`,
          paper: [
            R`ถ้า $n = 0$: $0 \le 0$`,
            R`ถ้า $n \ge 1$: $$\begin{aligned}n &= n \cdot 1 \\ &\le n \cdot n\end{aligned}$$ ∎`
          ],
          hints: ["แยกกรณี n = 0 และ n ≥ 1"],
          leanHints: ["intro n", "nlinarith จัดการอสมการที่มีการคูณได้"]
        },
        {
          id: "in-q3", source: "extra",
          title: "กำลังสองไม่เป็นลบ",
          statement: R`$\forall x \in \mathbb{R},\; x^2 \ge 0$`,
          lean: R`theorem sq_nonneg' : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  sorry`,
          solution: R`  intro x
  positivity`,
          paper: [R`ถ้า $x \ge 0$ ผลคูณของจำนวนไม่ลบไม่เป็นลบ ถ้า $x < 0$ ผลคูณของจำนวนลบสองตัวเป็นบวก ∎`],
          hints: ["แยกกรณีเครื่องหมายของ x"],
          leanHints: ["intro x", "positivity พิสูจน์ว่านิพจน์ไม่เป็นลบ / เป็นบวก"]
        },
        {
          id: "in-q4", source: "extra",
          title: "หักล้างด้วยตัวอย่างค้าน",
          statement: R`ข้อความ “ทุกจำนวนนับน้อยกว่า 10” เป็นเท็จ`,
          lean: R`theorem not_all_lt_ten : ¬ ∀ n : ℕ, n < 10 := by
  sorry`,
          solution: R`  intro h
  have := h 10
  omega`,
          paper: [R`ตัวอย่างค้าน: $n = 10$ ไม่น้อยกว่า 10 ∎`],
          hints: ["หาตัวอย่างค้านหนึ่งตัว"],
          leanHints: ["intro h สมมติว่าข้อความเป็นจริง", "have := h 10 ได้ 10 < 10", "omega เห็นข้อขัดแย้ง"]
        }
      ]
    },

    // ───────────────────────────── DISCRETE vs CONTINUOUS ─────────────────────────────
    {
      id: "discrete",
      name: "Discrete vs Continuous",
      th: "ไม่ต่อเนื่อง กับ ต่อเนื่อง",
      idea: "โครงสร้างไม่ต่อเนื่อง (discrete) เช่น จำนวนนับ จำนวนเต็ม เซตจำกัด กราฟ ประกอบด้วยสิ่งที่แยกจากกันและนับได้ ทุกจำนวนนับมี “ตัวถัดไป” และระหว่าง 2 กับ 3 ไม่มีจำนวนนับ ส่วนจำนวนจริงต่อเนื่อง (continuous): ระหว่างสองจำนวนใด ๆ มีจำนวนอื่นเสมอ จึงไม่มี “ตัวถัดไป” เพราะโครงสร้างไม่ต่อเนื่องเป็นแบบจำกัด/นับได้ หลายข้อความจึงตรวจได้ด้วยการไล่ทุกกรณี (decide) ซึ่งเป็นแนวคิดที่จะใช้ตลอดรายวิชา",
      form: R`$$\mathbb{N}: \;\neg\exists n,\; 2 < n < 3 \qquad\quad \mathbb{R}: \;a < b \;\Rightarrow\; a < \tfrac{a+b}{2} < b$$`,
      leanPattern: "rintro ⟨n, h1, h2⟩ → omega · use (a + b) / 2 → linarith",
      example: {
        title: "ตัวอย่าง: ระหว่าง 2 กับ 3 ไม่มีจำนวนนับ",
        statement: R`ไม่มีจำนวนนับ $n$ ที่ $2 < n < 3$`,
        paper: [R`ถ้า $n > 2$ แล้ว $n \ge 3$ เพราะจำนวนนับขยับทีละ 1 จึง $n < 3$ ไม่ได้ ∎`],
        lean: R`theorem no_nat_between : ¬ ∃ n : ℕ, 2 < n ∧ n < 3 := by
  -- rintro แยก ∃ และ ∧ ออกมาในบรรทัดเดียว
  rintro ⟨n, h1, h2⟩
  omega`
      },
      exercises: [
        {
          id: "in-d1", source: "extra",
          title: "จำนวนจริงหนาแน่น",
          statement: R`ระหว่างจำนวนจริงสองจำนวนที่ต่างกันมีจำนวนจริงอยู่เสมอ`,
          lean: R`theorem real_dense : ∀ a b : ℝ, a < b → ∃ c : ℝ, a < c ∧ c < b := by
  sorry`,
          solution: R`  intro a b h
  use (a + b) / 2
  constructor <;> linarith`,
          paper: [R`เลือก $c = \frac{a+b}{2}$ (ค่าเฉลี่ย) จาก $a < b$ ได้ $a < \frac{a+b}{2} < b$ ∎`],
          hints: ["ลองค่าเฉลี่ยของ a กับ b"],
          leanHints: ["intro a b h", "use (a + b) / 2", "constructor <;> linarith (ใช้ linarith กับทั้งสองข้าง)"]
        },
        {
          id: "in-d2", source: "extra",
          title: "ทุกจำนวนนับมีตัวถัดไป",
          statement: R`ทุกจำนวนนับ $n$ มีจำนวนนับ $m > n$ ที่เป็นตัวที่เล็กที่สุดที่มากกว่า $n$`,
          lean: R`theorem nat_successor : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∀ k : ℕ, n < k → m ≤ k := by
  sorry`,
          solution: R`  intro n
  use n + 1
  constructor
  · omega
  · intro k hk
    omega`,
          paper: [R`เลือก $m = n + 1$: $n < n + 1$ และถ้า $k > n$ แล้ว $k \ge n + 1$ ∎`],
          hints: ["ตัวถัดไปของ n คือ?"],
          leanHints: ["use n + 1", "constructor แยกสองส่วน", "ส่วนที่สอง: intro k hk แล้ว omega"]
        },
        {
          id: "in-d3", source: "extra",
          title: "จำนวนจริงบวกไม่มีตัวน้อยที่สุด",
          statement: R`ไม่มีจำนวนจริงบวกที่น้อยที่สุด`,
          lean: R`theorem no_least_pos_real : ¬ ∃ x : ℝ, 0 < x ∧ ∀ y : ℝ, 0 < y → x ≤ y := by
  sorry`,
          solution: R`  rintro ⟨x, hx, h⟩
  have := h (x / 2) (by linarith)
  linarith`,
          paper: [
            R`สมมติ (เพื่อหาข้อขัดแย้ง) $x$ เป็นจำนวนจริงบวกที่น้อยที่สุด`,
            R`แต่ $x/2$ ก็เป็นบวกและ $x/2 < x$ ขัดแย้ง ∎ <span class="muted">(ต่างจากจำนวนนับบวก ซึ่งมีตัวน้อยที่สุดคือ 1)</span>`
          ],
          hints: ["ถ้า x บวก แล้ว x/2 ล่ะ"],
          leanHints: ["rintro ⟨x, hx, h⟩", "have := h (x / 2) (by linarith) ได้ x ≤ x / 2", "linarith ขัดกับ hx"]
        },
        {
          id: "in-d4", source: "extra",
          title: "นับในเซตจำกัด",
          statement: R`จำนวนคู่ในเซต $\{0, 1, \dots, 9\}$ มี 5 จำนวน`,
          lean: R`theorem evens_below_ten : ((Finset.range 10).filter (fun n => n % 2 = 0)).card = 5 := by
  sorry`,
          solution: R`  decide`,
          paper: [R`$\{0, 2, 4, 6, 8\}$ มี 5 จำนวน ∎`],
          hints: ["เขียนออกมา"],
          leanHints: ["Finset.range 10 = {0, …, 9} และ .filter เลือกตัวที่ตรงเงื่อนไข", "decide ไล่ตรวจได้เพราะเซตจำกัด"]
        }
      ]
    }
  ];

  const warmup = {
    id: "in-w1", source: "extra",
    title: "อุ่นเครื่อง: ลองส่งคำตอบแรก",
    statement: R`$2^{10} = 1024$`,
    lean: R`theorem two_pow_ten : (2 : ℕ) ^ 10 = 1024 := by
  sorry`,
    solution: R`  norm_num`,
    paper: [R`$2^{10} = 1024$ ∎`],
    hints: ["คำนวณ"],
    leanHints: ["ลบ sorry แล้วพิมพ์ norm_num", "กดเปิดใน Lean 4 Web ดูว่าแผง Infoview ขึ้น No goals แล้วคัดลอกโค้ดกลับมาวางในช่องส่งคำตอบ"]
  };

  const quiz = [
    { q: R`ข้อใดเป็นโครงสร้างไม่ต่อเนื่อง`, options: ["อุณหภูมิในห้อง", "จำนวนนักศึกษาในห้อง", "ความยาวของเส้นตรง", "เวลาที่ผ่านไป"], answer: 1,
      why: "จำนวนนักศึกษานับได้เป็นจำนวนเต็ม ส่วนข้ออื่นวัดเป็นจำนวนจริง" },
    { q: R`ข้อใดเป็นเซตจำกัด`, options: ["ℕ", "จำนวนเฉพาะทั้งหมด", "สตริงบิตยาว 8", "ℝ"], answer: 2,
      why: R`สตริงบิตยาว 8 มี $2^8 = 256$ แบบ` },
    { q: R`ระหว่าง 0 กับ 1 มีจำนวนจริงกี่จำนวน`, options: ["0", "1", "จำนวนจำกัด", "ไม่จำกัด"], answer: 3,
      why: "ทุกช่วงของจำนวนจริงมีจำนวนจริงไม่จำกัด (หาค่าเฉลี่ยได้เรื่อย ๆ)" },
    { q: R`เป้าหมาย $p \to q$ ควรเริ่มด้วยคำสั่งใด`, options: ["intro hp", "constructor", "left", "use"], answer: 0,
      why: "สมมติ p ก่อน แล้วพิสูจน์ q" },
    { q: R`เป้าหมาย $p \land q$ ควรเริ่มด้วยคำสั่งใด`, options: ["intro", "constructor", "left", "rcases"], answer: 1,
      why: "แยกพิสูจน์ p และ q ทีละข้อ" },
    { q: R`เป้าหมาย $\exists n,\, n + 2 = 5$ ควรใช้คำสั่งใด`, options: ["intro n", "use 3", "constructor", "omega ไม่ได้"], answer: 1,
      why: "เสนอค่า n = 3" },
    { q: R`ต้องการหักล้าง “$\forall n,\, P(n)$” ใช้วิธีใดง่ายที่สุด`, options: ["พิสูจน์ทุกกรณี", "ตัวอย่างค้านหนึ่งตัว", "อุปนัยเชิงคณิตศาสตร์", "ทำไม่ได้"], answer: 1,
      why: "มีตัวหนึ่งที่ P(n) เป็นเท็จก็พอ" },
    { q: R`ใน Lean ค่า $(7 : \mathbb{N}) / 2$ เท่ากับเท่าไร`, options: ["3.5", "3", "4", "error"], answer: 1,
      why: "การหารจำนวนนับใน Lean ปัดเศษทิ้ง (เหมือน // ใน Python)" },
    { q: R`คำสั่งใดใช้ตรวจข้อความเกี่ยวกับเซตจำกัดโดยไล่ทุกกรณี`, options: ["decide", "intro", "linarith", "left"], answer: 0,
      why: "decide ใช้ได้เมื่อข้อความตัดสินได้ด้วยการคำนวณจำกัด" },
    { q: R`หัวข้อใดไม่อยู่ในรายวิชา Discrete Structure`, options: ["ทฤษฎีกราฟ", "การนับ", "แคลคูลัสเชิงอนุพันธ์", "ตรรกศาสตร์"], answer: 2,
      why: "อนุพันธ์อยู่บนจำนวนจริงต่อเนื่อง เป็นเนื้อหาแคลคูลัส" }
  ];

  const defs = [
    { term: "Discrete", def: "ประกอบด้วยสิ่งที่แยกจากกัน นับได้ เช่น ℕ, ℤ, เซตจำกัด, กราฟ" },
    { term: "Continuous", def: "ต่อเนื่อง ระหว่างสองค่ามีค่าอื่นเสมอ เช่น ℝ" },
    { term: "theorem", def: "<code>theorem ชื่อ : ข้อความ := by บทพิสูจน์</code>" },
    { term: "sorry", def: "ที่ว่างที่ยังไม่ได้พิสูจน์ — ต้องแทนให้หมด" },
    { term: "Goal", def: "สิ่งที่ยังต้องพิสูจน์ แสดงหลังเครื่องหมาย ⊢ ในแผง Infoview" },
    { term: "Hypothesis", def: "สมมติฐานที่มีให้ใช้ แสดงเหนือ ⊢ เช่น <code>hp : p</code>" },
    { term: "ℕ ℤ ℚ ℝ", def: "จำนวนนับ (รวม 0), จำนวนเต็ม, จำนวนตรรกยะ, จำนวนจริง" },
    { term: "Finset", def: "เซตจำกัด — <code>.card</code> คือจำนวนสมาชิก" }
  ];

  const tactics = [
    ["rfl", "สองข้างเท่ากันโดยการคำนวณตามนิยาม", "เห็นได้ชัด"],
    ["norm_num", "คำนวณตัวเลข เศษส่วน จำนวนเฉพาะ", "คำนวณ"],
    ["decide", "ไล่ตรวจทุกกรณีของข้อความที่มีกรณีจำกัด", "ตรวจทุกกรณี"],
    ["intro h", "สมมติข้างหน้าของ → หรือให้ตัวแปรของ ∀", "สมมติให้…"],
    ["exact h", "ปิดเป้าหมายด้วย h ที่ตรงกันพอดี", "ดังนั้น…"],
    ["constructor", "แยกเป้าหมาย p ∧ q เป็นสองข้อ", "พิสูจน์ทีละข้าง"],
    ["left / right", "เลือกพิสูจน์ข้างหนึ่งของ p ∨ q", "เพียงพอที่จะแสดงว่า…"],
    ["obtain ⟨hp, hq⟩ := h", "แยกสมมติฐาน h : p ∧ q (หรือ ∃)", "จาก h ได้…"],
    ["rcases h with hp | hq", "แยกกรณีของสมมติฐาน h : p ∨ q", "กรณีที่ 1 / กรณีที่ 2"],
    ["use a", "เสนอค่า a สำหรับเป้าหมาย ∃", "เลือก a"],
    ["omega / linarith", "ปิดสมการ/อสมการเชิงเส้น (ℕ ℤ / ℝ)", "จัดรูปแล้วได้"],
    ["nlinarith / positivity", "อสมการที่มีการคูณ / นิพจน์ไม่เป็นลบ", "อสมการ"]
  ];

  const symbols = [
    ["\\and", "∧"], ["\\or", "∨"], ["\\to", "→"], ["\\neg", "¬"], ["\\all", "∀"], ["\\ex", "∃"],
    ["\\N", "ℕ"], ["\\Z", "ℤ"], ["\\R", "ℝ"], ["\\mid", "∣"], ["\\le", "≤"], ["\\<", "⟨"], ["\\>", "⟩"]
  ];

  window.CHAPTER_DATA.intro = {
    id: "intro", no: 1, title: "Introduction",
    sections, quiz, defs, tactics, warmup,
    quizTitle: "บทนำ",
    quizSubtitle: "โครงสร้างไม่ต่อเนื่อง และคำสั่ง Lean พื้นฐาน",
    intro: {
      title: "เริ่มต้นกับ Lean",
      subtitle: "บทนี้ปูพื้นการใช้ Lean 4 ที่ใช้ตลอดรายวิชา",
      lead: R`แต่ละข้อมีโค้ด Lean ที่มีคำว่า <code>sorry</code> ให้กด <b>เปิดใน Lean 4 Web</b> แก้ <code>sorry</code> เป็นบทพิสูจน์ จนแผง Infoview ด้านขวาขึ้น <b>No goals</b> และไม่มีเส้นใต้สีแดง จากนั้นคัดลอกโค้ดกลับมาวางในช่องส่งคำตอบ<br>พิมพ์สัญลักษณ์ได้ด้วย <code>\</code> ตามด้วยชื่อ เช่น <code>\and</code> แล้วกดเว้นวรรค`,
      symbols,
      tacticsTitle: "คำสั่งพื้นฐาน",
      after: R`<p>เมื่อจบบทนี้ ให้ไปต่อที่ <a href="proofs.html">บทที่ 3 Proofs and Induction</a> ซึ่งมีคำอธิบาย Lean ละเอียดขึ้น หรือบทอื่นตามลำดับรายวิชา</p>`
    }
  };
})();
