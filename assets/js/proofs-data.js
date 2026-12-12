// ข้อมูลแบบฝึกหัดบท "Proofs and Induction" (เขียนบทพิสูจน์ด้วย Lean 4)
//
// สัญลักษณ์คณิตศาสตร์ในข้อความใช้ LaTeX ระหว่าง $...$ หรือ $$...$$
//
// โครงสร้างแบบฝึกหัด:
//   id, title, statement : โจทย์ (ภาษาคน)
//   prelude              : ชุดนิยามที่ต้องใส่ก่อนโจทย์ ดู LEAN_PRELUDES
//   lean                 : โจทย์ใน Lean (มี sorry ให้นักศึกษาแทนด้วยบทพิสูจน์)
//   solution             : เฉลย Lean (แทนที่ sorry)
//   paper                : แนวคิดบทพิสูจน์บนกระดาษ
//   hints                : คำใบ้ด้านคณิตศาสตร์
//   leanHints            : คำใบ้ด้าน Lean (tactic ที่ควรใช้)
//   source               : "slide" = กิจกรรมในสไลด์, "extra" = โจทย์เพิ่มเติม
const R = String.raw;

// ตั้งค่า LEAN_WEB / SHOW_LEAN_SOLUTIONS อยู่ใน assets/js/app.js

window.LEAN_PRELUDES = {
  parity: R`-- นิยามตามสไลด์ (ไม่ต้องแก้ส่วนนี้)
/-- n เป็นจำนวนคู่ เมื่อ n = 2k -/
def IsEven (n : ℤ) : Prop := ∃ k, n = 2 * k
/-- n เป็นจำนวนคี่ เมื่อ n = 2k + 1 -/
def IsOdd (n : ℤ) : Prop := ∃ k, n = 2 * k + 1

/-- ทุกจำนวนเต็มเป็นจำนวนคู่หรือจำนวนคี่ -/
theorem even_or_odd (n : ℤ) : IsEven n ∨ IsOdd n := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

/-- ไม่เป็นจำนวนคู่ ก็คือ เป็นจำนวนคี่ -/
theorem not_even_iff_odd (n : ℤ) : ¬ IsEven n ↔ IsOdd n := by
  constructor
  · intro h
    rcases even_or_odd n with he | ho
    · exact absurd he h
    · exact ho
  · rintro ⟨a, ha⟩ ⟨b, hb⟩
    omega

/-- ไม่เป็นจำนวนคี่ ก็คือ เป็นจำนวนคู่ -/
theorem not_odd_iff_even (n : ℤ) : ¬ IsOdd n ↔ IsEven n := by
  rw [← not_even_iff_odd, not_not]`,

  square: R`-- นิยามตามสไลด์ (ไม่ต้องแก้ส่วนนี้)
/-- a เป็นกำลังสองสมบูรณ์ เมื่อ a = b² สำหรับจำนวนเต็ม b บางตัว -/
def IsPerfectSquare (a : ℤ) : Prop := ∃ b, a = b ^ 2`
};

window.PROOF_DEFS = [
  { term: "จำนวนคู่ (even)", def: R`$n$ เป็นจำนวนคู่ เมื่อมีจำนวนเต็ม $k$ ที่ $n = 2k$ — ใน Lean: <code>IsEven n</code>` },
  { term: "จำนวนคี่ (odd)", def: R`$n$ เป็นจำนวนคี่ เมื่อมีจำนวนเต็ม $k$ ที่ $n = 2k+1$ — ใน Lean: <code>IsOdd n</code>` },
  { term: "กำลังสองสมบูรณ์", def: R`$a = b^2$ สำหรับจำนวนเต็ม $b$ บางตัว — ใน Lean: <code>IsPerfectSquare a</code>` },
  { term: "การหารลงตัว", def: R`$d \mid n$ เมื่อมีจำนวนเต็ม $k$ ที่ $n = dk$ — ใน Lean: <code>d ∣ n</code> (พิมพ์ <code>\mid</code>)` },
  { term: "จำนวนอตรรกยะ", def: R`ไม่สามารถเขียนเป็น $p/q$ ได้ — ใน Lean: <code>Irrational x</code>` }
];

// ตารางคำสั่ง (tactic) ที่ใช้บ่อย
window.LEAN_TACTICS = [
  ["intro h", "สมมติ X เมื่อเป้าหมายเป็น X → Y", "สมมติ X"],
  ["obtain ⟨k, hk⟩ := h", "แตก h : ∃ k, ... ออกเป็น k และ hk", "“จะได้ n = 2k สำหรับจำนวนเต็ม k”"],
  ["use k  /  exact ⟨k, ?_⟩", "พิสูจน์ ∃ โดยเลือกพยาน k", "“เลือก k = …”"],
  ["rw [h]", "แทนค่าตามสมการ h : a = b ในเป้าหมาย", "แทนค่า"],
  ["ring", "ปิดเป้าหมายที่เป็นสมการพีชคณิต", "จัดรูปพีชคณิต"],
  ["linarith  /  nlinarith", "ปิดเป้าหมายอสมการ (เชิงเส้น / ไม่เชิงเส้น) จากสมมติฐาน", "บวก/คูณอสมการ"],
  ["omega", "ปิดเป้าหมายเลขจำนวนเต็มเชิงเส้น (+, −, คูณค่าคงที่, /, %)", "เลขคณิตจำนวนเต็ม"],
  ["norm_num", "คำนวณตัวเลข เช่น 2^4 < 24", "คำนวณ"],
  ["contrapose h", "เปลี่ยน h : X ⊢ Y เป็น h : ¬Y ⊢ ¬X", "แย้งสลับที่"],
  ["by_contra h", "สมมติ h : ¬Y แล้วต้องหาข้อขัดแย้ง (False)", "สมมติเพื่อหาข้อขัดแย้ง"],
  ["push Not at h", "(ชื่อเดิม push_neg) ดัน ¬ เข้าข้างใน เช่น ¬(A ∨ B) ⇒ ¬A ∧ ¬B, ¬(a ≥ b) ⇒ a < b", "De Morgan / ปฏิเสธ"],
  ["rcases h with h1 | h2", "แยกกรณีจาก h : A ∨ B", "แยกกรณี"],
  ["by_cases h : P", "แยกกรณี P จริง และ P เท็จ", "แยกกรณี"],
  ["interval_cases n", "ตรวจทุกค่า n ในช่วงจำกัด", "ตรวจทุกกรณี"],
  ["induction n with\n| zero => …\n| succ k ih => …", "อุปนัยบน n (ih คือสมมติฐานอุปนัย)", "ขั้นฐาน + ขั้นอุปนัย"],
  ["induction n, hn using Nat.le_induction", "อุปนัยที่เริ่มจาก n = b (เมื่อมี hn : b ≤ n)", "ขั้นฐานที่ b"]
];

window.PROOF_SECTIONS = [
  // ───────────────────────────── DIRECT ─────────────────────────────
  {
    id: "direct",
    name: "Direct Proof",
    th: "การพิสูจน์โดยตรง",
    idea: "เริ่มจากสมมติฐาน X แล้วอนุมานทีละขั้นด้วยนิยามและพีชคณิต จนได้ข้อสรุป Y",
    form: R`$$X \Rightarrow Y:\quad \text{สมมติ } X \;\to\; \cdots \;\to\; Y$$`,
    leanPattern: "obtain แตกนิยามของสมมติฐาน → exact ⟨พยาน, by rw [...]; ring⟩",
    example: {
      title: "ตัวอย่างจากสไลด์: n คู่ ⇒ n² คู่",
      statement: R`ให้ $n$ เป็นจำนวนเต็ม ถ้า $n$ เป็นจำนวนคู่ แล้ว $n^2$ เป็นจำนวนคู่`,
      paper: [
        R`ถ้า $n$ เป็นจำนวนคู่ จะได้ $n = 2k$ สำหรับจำนวนเต็ม $k$`,
        R`$$\begin{aligned}n^2 &= (2k)^2 \\ &= 4k^2 \\ &= 2(2k^2)\end{aligned}$$ ซึ่งเป็นจำนวนคู่ ∎`
      ],
      prelude: ["parity"],
      lean: R`theorem even_sq (n : ℤ) (h : IsEven n) : IsEven (n ^ 2) := by
  -- จาก h : n เป็นจำนวนคู่ จะได้ k และ hk : n = 2 * k
  obtain ⟨k, hk⟩ := h
  -- เลือกพยาน 2k² แล้วพิสูจน์ n² = 2 * (2k²) โดยแทน n = 2k และจัดรูป
  exact ⟨2 * k ^ 2, by rw [hk]; ring⟩`
    },
    exercises: [
      {
        id: "d1", source: "slide",
        title: "ผลคูณของกำลังสองสมบูรณ์",
        statement: R`ถ้า $m$ และ $n$ เป็นกำลังสองสมบูรณ์ทั้งคู่ แล้ว $mn$ เป็นกำลังสองสมบูรณ์`,
        prelude: ["square"],
        lean: R`theorem perfect_square_mul (m n : ℤ)
    (hm : IsPerfectSquare m) (hn : IsPerfectSquare n) :
    IsPerfectSquare (m * n) := by
  sorry`,
        solution: R`  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a * b, by rw [ha, hb]; ring⟩`,
        paper: [
          R`$m = a^2$ และ $n = b^2$ สำหรับจำนวนเต็ม $a, b$`,
          R`$$\begin{aligned}mn &= a^2 b^2 \\ &= (ab)^2\end{aligned}$$ และ $ab$ เป็นจำนวนเต็ม ดังนั้น $mn$ เป็นกำลังสองสมบูรณ์ ∎`
        ],
        hints: ["เขียน m และ n ตามนิยาม โดยใช้ตัวแปรคนละตัว", "ลองคูณแล้วจัดให้อยู่ในรูป (สิ่งหนึ่ง)²"],
        leanHints: ["ใช้ obtain ⟨a, ha⟩ := hm และ obtain ⟨b, hb⟩ := hn", "เป้าหมายคือ ∃ c, m * n = c ^ 2 — ใช้ exact ⟨a * b, by rw [ha, hb]; ring⟩"]
      },
      {
        id: "d2", source: "slide",
        title: "ผลบวกของจำนวนคี่สองจำนวน",
        statement: R`ผลบวกของจำนวนคี่สองจำนวนเป็นจำนวนคู่`,
        prelude: ["parity"],
        lean: R`theorem odd_add_odd (a b : ℤ) (ha : IsOdd a) (hb : IsOdd b) :
    IsEven (a + b) := by
  sorry`,
        solution: R`  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨k + m + 1, by rw [hk, hm]; ring⟩`,
        paper: [
          R`$a = 2k+1$ และ $b = 2m+1$ สำหรับจำนวนเต็ม $k, m$`,
          R`$$\begin{aligned}a + b &= 2k + 2m + 2 \\ &= 2(k + m + 1)\end{aligned}$$ ดังนั้นเป็นจำนวนคู่ ∎`
        ],
        hints: ["เขียนจำนวนคี่แต่ละตัวในรูป 2(...)+1 ด้วยตัวแปรคนละตัว", "บวกกันแล้วดึง 2 ออกเป็นตัวร่วม"],
        leanHints: ["แตก ha และ hb ด้วย obtain", "พยานของ IsEven (a + b) คือ k + m + 1"]
      },
      {
        id: "d3", source: "slide",
        title: "ผลคูณของจำนวนคี่สองจำนวน",
        statement: R`ผลคูณของจำนวนเต็มคี่สองจำนวนใด ๆ เป็นจำนวนคี่`,
        prelude: ["parity"],
        lean: R`theorem odd_mul_odd (a b : ℤ) (ha : IsOdd a) (hb : IsOdd b) :
    IsOdd (a * b) := by
  sorry`,
        solution: R`  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨2 * k * m + k + m, by rw [hk, hm]; ring⟩`,
        paper: [
          R`$a = 2k+1$, $b = 2m+1$`,
          R`$$\begin{aligned}ab &= 4km + 2k + 2m + 1 \\ &= 2(2km + k + m) + 1\end{aligned}$$ ดังนั้นเป็นจำนวนคี่ ∎`
        ],
        hints: ["กระจาย (2k+1)(2m+1) ให้ครบทุกพจน์", "จัดให้อยู่ในรูป 2(...)+1"],
        leanHints: ["พยานคือ 2 * k * m + k + m", "ring จะจัดรูปทั้งสองข้างให้เอง"]
      },
      {
        id: "d4", source: "slide",
        title: "เศษเท่ากัน ผลต่างหารลงตัว",
        statement: R`ถ้า $a \,\%\, n = b \,\%\, n$ แล้ว $(a - b) \,\%\, n = 0$`,
        prelude: [],
        lean: R`theorem sub_emod_eq_zero (a b n : ℤ) (h : a % n = b % n) :
    (a - b) % n = 0 := by
  sorry`,
        solution: R`  rw [Int.sub_emod, h, sub_self, Int.zero_emod]`,
        paper: [
          R`ให้ $a = nq_1 + r$ และ $b = nq_2 + r$ (division algorithm)`,
          R`$a - b = n(q_1 - q_2)$ ดังนั้น $(a - b) \,\%\, n = 0$ ∎`
        ],
        hints: ["เขียน a และ b ในรูป n·q + r ที่มีเศษ r เท่ากัน", "ลบกันแล้วพจน์ r หายไป"],
        leanHints: [
          "ทฤษฎีบท Int.sub_emod : (a - b) % n = (a % n - b % n) % n",
          "หลัง rw [Int.sub_emod, h] จะเหลือ (b % n - b % n) % n = 0 — ใช้ sub_self และ Int.zero_emod"
        ]
      }
    ]
  },

  // ─────────────────────────── CONTRAPOSITIVE ───────────────────────────
  {
    id: "contrapositive",
    name: "Proof by Contrapositive",
    th: "การพิสูจน์โดยแย้งสลับที่",
    idea: "สมมติว่าข้อสรุป Y เป็นเท็จ แล้วอนุมานจนได้ว่าสมมติฐาน X เป็นเท็จด้วย (เพราะ X → Y สมมูลกับ ¬Y → ¬X)",
    form: R`$$(X \Rightarrow Y) \;\equiv\; (\neg Y \Rightarrow \neg X)$$`,
    warn: R`ระวังสับสน: <b>converse</b> คือ $Y \Rightarrow X$ และ <b>inverse</b> คือ $\neg X \Rightarrow \neg Y$ — ทั้งสองแบบ<b>ไม่</b>สมมูลกับประพจน์เดิม`,
    leanPattern: "contrapose h → rw [not_even_iff_odd] at h ⊢ → พิสูจน์โดยตรง",
    example: {
      title: "ตัวอย่างจากสไลด์: n² คู่ ⇒ n คู่",
      statement: R`ให้ $n$ เป็นจำนวนเต็ม ถ้า $n^2$ เป็นจำนวนคู่ แล้ว $n$ เป็นจำนวนคู่`,
      paper: [
        R`ประพจน์แย้งสลับที่: ถ้า $n$ ไม่เป็นจำนวนคู่ แล้ว $n^2$ ไม่เป็นจำนวนคู่`,
        R`สมมติ $n = 2k+1$ จะได้ $n^2 = 2(2k^2 + 2k) + 1$ เป็นจำนวนคี่ ∎`
      ],
      prelude: ["parity"],
      lean: R`theorem even_of_sq_even (n : ℤ) (h : IsEven (n ^ 2)) : IsEven n := by
  -- เปลี่ยนเป็น ¬(n คู่) → ¬(n² คู่)
  contrapose h
  -- ¬IsEven คือ IsOdd (ใช้ทฤษฎีบทที่ให้ไว้ด้านบน)
  rw [not_even_iff_odd] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k ^ 2 + 2 * k, by rw [hk]; ring⟩`
    },
    exercises: [
      {
        id: "c1", source: "slide",
        title: "ค่าลบของจำนวนคู่",
        statement: R`ถ้า $n$ เป็นจำนวนเต็มคู่ แล้ว $-n$ เป็นจำนวนคู่ (พิสูจน์โดยแย้งสลับที่)`,
        prelude: ["parity"],
        lean: R`theorem neg_even (n : ℤ) (h : IsEven n) : IsEven (-n) := by
  sorry`,
        solution: R`  contrapose h
  rw [not_even_iff_odd] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨-k - 1, by omega⟩`,
        paper: [
          R`แย้งสลับที่: ถ้า $-n$ เป็นจำนวนคี่ แล้ว $n$ เป็นจำนวนคี่`,
          R`$-n = 2k + 1 \Rightarrow n = 2(-k-1) + 1$ เป็นจำนวนคี่ ∎`
        ],
        hints: ["X = 'n คู่', Y = '−n คู่' ดังนั้น ¬Y → ¬X คือ?", "จาก −n = 2k+1 จัดรูปหา n"],
        leanHints: ["เริ่มด้วย contrapose h แล้ว rw [not_even_iff_odd] at h ⊢", "พยานคือ -k - 1 และปิดด้วย omega"]
      },
      {
        id: "c2", source: "extra",
        title: "ถ้า 3n + 2 เป็นจำนวนคี่",
        statement: R`ถ้า $3n + 2$ เป็นจำนวนคี่ แล้ว $n$ เป็นจำนวนคี่`,
        prelude: ["parity"],
        lean: R`theorem odd_of_three_mul_add_two (n : ℤ) (h : IsOdd (3 * n + 2)) :
    IsOdd n := by
  sorry`,
        solution: R`  contrapose h
  rw [not_odd_iff_even] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact ⟨3 * k + 1, by rw [hk]; ring⟩`,
        paper: [
          R`แย้งสลับที่: ถ้า $n$ เป็นจำนวนคู่ แล้ว $3n + 2$ เป็นจำนวนคู่`,
          R`$n = 2k \Rightarrow 3n + 2 = 2(3k + 1)$ ∎`
        ],
        hints: ["¬Y คือ 'n เป็นจำนวนคู่'", "แทน n = 2k ใน 3n + 2"],
        leanHints: ["คราวนี้ใช้ not_odd_iff_even", "พยานคือ 3 * k + 1"]
      },
      {
        id: "c3", source: "extra",
        title: "ผลคูณเป็นจำนวนคู่",
        statement: R`ถ้า $mn$ เป็นจำนวนคู่ แล้ว $m$ เป็นจำนวนคู่ หรือ $n$ เป็นจำนวนคู่`,
        prelude: ["parity"],
        lean: R`theorem even_or_even_of_mul (m n : ℤ) (h : IsEven (m * n)) :
    IsEven m ∨ IsEven n := by
  sorry`,
        solution: R`  contrapose h
  push Not at h
  rw [not_even_iff_odd, not_even_iff_odd] at h
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  rw [not_even_iff_odd]
  exact ⟨2 * k * l + k + l, by rw [hk, hl]; ring⟩`,
        paper: [
          R`แย้งสลับที่: ถ้า $m$ คี่ <b>และ</b> $n$ คี่ แล้ว $mn$ คี่ (De Morgan: $\neg(A \lor B) \equiv \neg A \land \neg B$)`,
          R`$$\begin{aligned}mn &= (2k+1)(2l+1) \\ &= 2(2kl + k + l) + 1\end{aligned}$$ ∎`
        ],
        hints: ["ปฏิเสธ 'm คู่ หรือ n คู่' ด้วยกฎของ De Morgan", "ส่วนที่เหลือเหมือนโจทย์ผลคูณของจำนวนคี่"],
        leanHints: ["หลัง contrapose h ใช้ push Not at h จะได้ ¬IsEven m ∧ ¬IsEven n", "แตก ∧ ด้วย obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h"]
      },
      {
        id: "c4", source: "extra",
        title: "อสมการของจำนวนจริง",
        statement: R`ให้ $x, y$ เป็นจำนวนจริง ถ้า $x + y \ge 2$ แล้ว $x \ge 1$ หรือ $y \ge 1$`,
        prelude: [],
        lean: R`theorem one_le_or_one_le (x y : ℝ) (h : x + y ≥ 2) : x ≥ 1 ∨ y ≥ 1 := by
  sorry`,
        solution: R`  contrapose! h
  obtain ⟨hx, hy⟩ := h
  linarith`,
        paper: [
          R`แย้งสลับที่: ถ้า $x < 1$ และ $y < 1$ แล้ว $x + y < 2$`,
          R`บวกอสมการ: $$\begin{aligned}x + y &< 1 + 1 \\ &= 2\end{aligned}$$ ∎`
        ],
        hints: ["¬(x ≥ 1 ∨ y ≥ 1) ≡ x < 1 ∧ y < 1", "บวกอสมการสองข้างเข้าด้วยกัน"],
        leanHints: ["contrapose! h (มี !) จะดัน ¬ เข้าข้างในให้อัตโนมัติ", "ปิดด้วย linarith"]
      }
    ]
  },

  // ─────────────────────────── CONTRADICTION ───────────────────────────
  {
    id: "contradiction",
    name: "Proof by Contradiction",
    th: "การพิสูจน์โดยข้อขัดแย้ง",
    idea: "สมมติทั้งว่า X เป็นจริงและ Y เป็นเท็จ แล้วอนุมานจนเกิดข้อขัดแย้ง จึงสรุปว่า Y ต้องเป็นจริง",
    form: R`$$(X \land \neg Y) \Rightarrow \bot \quad\therefore\quad X \Rightarrow Y$$`,
    leanPattern: "by_contra h → (push Not at h) → อนุมานจนได้สิ่งที่ขัดกัน → omega / linarith / exact",
    example: {
      title: "ตัวอย่างจากสไลด์: n² คู่ ⇒ n คู่ (โดยข้อขัดแย้ง)",
      statement: R`ให้ $n$ เป็นจำนวนเต็ม ถ้า $n^2$ เป็นจำนวนคู่ แล้ว $n$ เป็นจำนวนคู่ <br><span class="muted">(สไลด์ยังมีตัวอย่าง √2 เป็นอตรรกยะ ซึ่งใน Mathlib มีชื่อว่า <code>irrational_sqrt_two</code>)</span>`,
      paper: [
        R`สมมติว่า $n^2$ เป็นจำนวนคู่ แต่ $n$ เป็นจำนวนคี่: $n = 2k + 1$, $n^2 = 2m$`,
        R`$$\begin{aligned}2m &= n^2 \\ &= 2(2k^2 + 2k) + 1\end{aligned}$$ — จำนวนคู่เท่ากับจำนวนคี่ ขัดแย้ง ∎`
      ],
      prelude: ["parity"],
      lean: R`theorem even_of_sq_even' (n : ℤ) (h : IsEven (n ^ 2)) : IsEven n := by
  -- สมมติ hn : ¬(n คู่) แล้วต้องหาข้อขัดแย้ง
  by_contra hn
  rw [not_even_iff_odd] at hn
  obtain ⟨k, hk⟩ := hn
  obtain ⟨m, hm⟩ := h
  -- 2(2k² + 2k) + 1 = 2m : คี่ = คู่
  have h2 : 2 * (2 * k ^ 2 + 2 * k) + 1 = 2 * m := by rw [← hm, hk]; ring
  omega`
    },
    exercises: [
      {
        id: "x1", source: "slide",
        title: "อสมการ AM–GM",
        statement: R`ให้ $x, y \ge 0$ จงพิสูจน์ว่า $\dfrac{x + y}{2} \ge \sqrt{xy}$`,
        prelude: [],
        lean: R`theorem am_gm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) / 2 ≥ Real.sqrt (x * y) := by
  sorry`,
        solution: R`  by_contra h
  push Not at h
  have hpos : 0 ≤ (x + y) / 2 := by positivity
  nlinarith [mul_self_lt_mul_self hpos h, Real.mul_self_sqrt (mul_nonneg hx hy),
    sq_nonneg (x - y)]`,
        paper: [
          R`สมมติ $\frac{x+y}{2} < \sqrt{xy}$ ทั้งสองข้างไม่เป็นลบ ยกกำลังสอง: $\frac{(x+y)^2}{4} < xy$`,
          R`$x^2 - 2xy + y^2 < 0$ คือ $(x - y)^2 < 0$ ขัดแย้งกับ $(x-y)^2 \ge 0$ ∎`
        ],
        hints: ["ปฏิเสธ ≥ ให้ถูก: ได้ <", "ทำให้เกิด (x − y)²"],
        leanHints: [
          "by_contra h แล้ว push Not at h จะได้ h : (x + y) / 2 < √(x * y)",
          "mul_self_lt_mul_self : 0 ≤ a → a < b → a * a < b * b",
          "Real.mul_self_sqrt : 0 ≤ a → √a * √a = a — ส่งทั้งหมดให้ nlinarith พร้อม sq_nonneg (x - y)"
        ]
      },
      {
        id: "x2", source: "slide",
        title: "จำนวนเฉพาะมีอนันต์ตัว",
        statement: R`จำนวนเฉพาะมีอยู่อนันต์ตัว — ใน Lean เขียนเป็น “ทุก $n$ มีจำนวนเฉพาะ $p \ge n$”`,
        prelude: [],
        lean: R`theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p := by
  sorry`,
        solution: R`  have hN : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime hN
  refine ⟨(n.factorial + 1).minFac, ?_, hp⟩
  by_contra hlt
  push Not at hlt
  have h1 : (n.factorial + 1).minFac ∣ n.factorial :=
    (Nat.Prime.dvd_factorial hp).mpr hlt.le
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)`,
        paper: [
          R`ให้ $N = n! + 1$ และ $p$ เป็นตัวประกอบเฉพาะที่น้อยที่สุดของ $N$`,
          R`สมมติ $p < n$ จะได้ $p \mid n!$ และ $p \mid N$ จึง $p \mid 1$ ขัดแย้ง ดังนั้น $p \ge n$ ∎`,
          R`<span class="muted">(เป็นแนวคิดเดียวกับในสไลด์ที่ใช้ $p_1 p_2 \cdots p_k + 1$)</span>`
        ],
        hints: ["พิจารณา N = n! + 1", "ถ้า d หาร a และ a + 1 ลงตัว แล้ว d หาร 1 ลงตัว"],
        leanHints: [
          "Nat.minFac_prime : N ≠ 1 → (Nat.minFac N).Prime",
          "Nat.Prime.dvd_factorial : p.Prime → (p ∣ n! ↔ p ≤ n)",
          "Nat.dvd_add_right : k ∣ m → (k ∣ m + n ↔ k ∣ n)"
        ]
      },
      {
        id: "x3", source: "extra",
        title: "สมการที่ไม่มีคำตอบเป็นจำนวนเต็ม",
        statement: R`ไม่มีจำนวนเต็ม $a, b$ ที่ทำให้ $18a + 6b = 1$`,
        prelude: [],
        lean: R`theorem no_int_solution : ¬ ∃ a b : ℤ, 18 * a + 6 * b = 1 := by
  sorry`,
        solution: R`  rintro ⟨a, b, h⟩
  have h6 : 6 * (3 * a + b) = 1 := by linarith
  omega`,
        paper: [
          R`สมมติมี $a, b$ ที่ $18a + 6b = 1$ จะได้ $6(3a + b) = 1$`,
          R`ด้านซ้ายหารด้วย 6 ลงตัว แต่ 1 หารด้วย 6 ไม่ลงตัว ขัดแย้ง ∎`
        ],
        hints: ["ดึงตัวร่วม 6 ออกมา"],
        leanHints: ["เป้าหมาย ¬ ∃ … คือ (∃ …) → False — ใช้ rintro ⟨a, b, h⟩", "omega ปิดได้เมื่อเห็น 6 * (…) = 1"]
      }
    ]
  },

  // ─────────────────────────── CASES & EXAMPLES ───────────────────────────
  {
    id: "cases",
    name: "Proof by Cases and Examples",
    th: "การพิสูจน์แบบแยกกรณีและยกตัวอย่าง",
    idea: "แบ่งเป็นหลายกรณีโดยต้องครอบคลุมทุกกรณี · ข้อความ 'มีอยู่' (∃) พิสูจน์ด้วยตัวอย่าง · ข้อความ 'สำหรับทุก' (∀) หักล้างด้วยตัวอย่างค้าน",
    form: R`$$\big[(C_1 \lor C_2) \land (C_1 \Rightarrow Y) \land (C_2 \Rightarrow Y)\big] \Rightarrow Y \qquad P(a) \Rightarrow \exists x\,P(x)$$`,
    leanPattern: "rcases … with h | h / by_cases / interval_cases · ∃ ใช้ ⟨ตัวอย่าง, by norm_num⟩",
    example: {
      title: "ตัวอย่างจากสไลด์: |x²| = |x|²",
      statement: R`สำหรับทุกจำนวนจริง $x$, $|x^2| = |x|^2$`,
      paper: [
        R`กรณี $x \ge 0$: $$\begin{aligned}|x^2| &= x^2 \\ &= |x|^2\end{aligned}$$`,
        R`กรณี $x < 0$: $$\begin{aligned}|x^2| &= x^2 \\ &= (-x)^2 \\ &= |x|^2\end{aligned}$$ ∎`
      ],
      prelude: [],
      lean: R`theorem abs_sq' (x : ℝ) : |x ^ 2| = |x| ^ 2 := by
  -- แยกกรณี x ≥ 0 หรือ x < 0
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by positivity)]
  · rw [abs_of_neg h, abs_of_nonneg (by positivity)]
    ring`
    },
    exercises: [
      {
        id: "k1", source: "slide",
        title: "ตรวจทุกกรณีในโดเมนจำกัด",
        statement: R`$(n + 1)^2 \ge 2^n$ สำหรับทุกจำนวนเต็ม $0 \le n \le 5$`,
        prelude: [],
        lean: R`theorem sq_ge_two_pow : ∀ n : ℕ, n ≤ 5 → 2 ^ n ≤ (n + 1) ^ 2 := by
  sorry`,
        solution: R`  intro n hn
  interval_cases n <;> norm_num`,
        paper: [
          R`$n=0:\ 1 \ge 1,\ n=1:\ 4 \ge 2,\ n=2:\ 9 \ge 4$`,
          R`$n=3:\ 16 \ge 8,\ n=4:\ 25 \ge 16,\ n=5:\ 36 \ge 32$ ∎`
        ],
        hints: ["โดเมนมีกี่ค่า? ตรวจทีละค่า"],
        leanHints: ["intro n hn แล้ว interval_cases n", "ใช้ <;> norm_num เพื่อปิดทุกกรณีพร้อมกัน"]
      },
      {
        id: "k2", source: "slide",
        title: "พิสูจน์การมีอยู่",
        statement: R`มีจำนวนเต็ม $n$ บางตัวที่ $(n + 1)^2 \ge 2^n$`,
        prelude: [],
        lean: R`theorem exists_sq_ge_two_pow : ∃ n : ℕ, 2 ^ n ≤ (n + 1) ^ 2 := by
  sorry`,
        solution: R`  exact ⟨1, by norm_num⟩`,
        paper: [R`เลือก $n = 1$: $$\begin{aligned}(1+1)^2 &= 4 \\ &\ge 2\end{aligned}$$ ∎`],
        hints: ["ข้อความ ∃ ต้องการตัวอย่างเพียงหนึ่งตัว"],
        leanHints: ["ใช้ use 1 แล้ว norm_num หรือ exact ⟨1, by norm_num⟩"]
      },
      {
        id: "k3", source: "slide",
        title: "xʸ เป็นตรรกยะ (non-constructive)",
        statement: R`มีจำนวนอตรรกยะ $x$ และ $y$ ที่ทำให้ $x^y$ เป็นจำนวนตรรกยะ`,
        prelude: [],
        lean: R`theorem exists_irrational_rpow :
    ∃ x y : ℝ, Irrational x ∧ Irrational y ∧ ¬ Irrational (x ^ y) := by
  sorry`,
        solution: R`  by_cases h : Irrational (Real.sqrt 2 ^ Real.sqrt 2)
  · refine ⟨Real.sqrt 2 ^ Real.sqrt 2, Real.sqrt 2, h, irrational_sqrt_two, ?_⟩
    rw [← Real.rpow_mul (Real.sqrt_nonneg 2),
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact fun h2 => h2 ⟨2, by norm_num⟩
  · exact ⟨Real.sqrt 2, Real.sqrt 2, irrational_sqrt_two, irrational_sqrt_two, h⟩`,
        paper: [
          R`แยกกรณีว่า $\sqrt2^{\sqrt2}$ เป็นอตรรกยะหรือไม่`,
          R`ถ้าไม่เป็น: เลือก $x = y = \sqrt2$ ก็เสร็จ`,
          R`ถ้าเป็น: เลือก $x = \sqrt2^{\sqrt2}$, $y = \sqrt2$ จะได้ $$\begin{aligned}x^y &= \sqrt2^{2} \\ &= 2\end{aligned}$$ ∎`
        ],
        hints: ["แยกกรณีว่า √2^√2 เป็นอตรรกยะหรือไม่", "(a^b)^c = a^(bc)"],
        leanHints: [
          "by_cases h : Irrational (Real.sqrt 2 ^ Real.sqrt 2)",
          "irrational_sqrt_two : Irrational √2 มีให้ใน Mathlib",
          "Real.rpow_mul : 0 ≤ x → x ^ (y * z) = (x ^ y) ^ z",
          "Irrational x นิยามว่า x ∉ Set.range (ℚ → ℝ) ดังนั้น ¬Irrational 2 พิสูจน์ด้วย fun h2 => h2 ⟨2, by norm_num⟩"
        ]
      },
      {
        id: "k4", source: "extra",
        title: "n² + n เป็นจำนวนคู่",
        statement: R`$n^2 + n$ เป็นจำนวนคู่ สำหรับทุกจำนวนเต็ม $n$`,
        prelude: ["parity"],
        lean: R`theorem sq_add_self_even (n : ℤ) : IsEven (n ^ 2 + n) := by
  sorry`,
        solution: R`  rcases even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
  · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩`,
        paper: [
          R`กรณี $n = 2k$: $n^2 + n = 2(2k^2 + k)$`,
          R`กรณี $n = 2k+1$: $n^2 + n = 2(2k^2 + 3k + 1)$ — ครอบคลุมทุกกรณี ∎`
        ],
        hints: ["แยกกรณีตามภาวะคู่/คี่ของ n"],
        leanHints: ["ใช้ทฤษฎีบท even_or_odd n ที่ให้ไว้ด้านบน", "rcases even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩"]
      },
      {
        id: "k5", source: "extra",
        title: "หักล้างด้วยตัวอย่างค้าน",
        statement: R`ข้อความ “สำหรับทุกจำนวนธรรมชาติ $n$, $n^2 + n + 41$ เป็นจำนวนเฉพาะ” เป็นเท็จ`,
        prelude: [],
        lean: R`theorem not_all_prime : ¬ ∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41) := by
  sorry`,
        solution: R`  intro h
  have h40 := h 40
  norm_num at h40`,
        paper: [R`ตัวอย่างค้าน $n = 40$: $$\begin{aligned}40^2 + 40 + 41 &= 1681 \\ &= 41^2\end{aligned}$$ ไม่เป็นจำนวนเฉพาะ ∎`],
        hints: ["ลอง n ที่ทำให้ทุกพจน์มีตัวประกอบ 41"],
        leanHints: ["intro h แล้ว have h40 := h 40", "norm_num at h40 จะตรวจได้ว่า 1681 ไม่เป็นจำนวนเฉพาะ"]
      }
    ]
  },

  // ─────────────────────────── INDUCTION ───────────────────────────
  {
    id: "induction",
    name: "Proof by Induction",
    th: "การพิสูจน์โดยอุปนัยเชิงคณิตศาสตร์",
    idea: "1) ตั้ง P(n)  2) พิสูจน์ขั้นฐาน (base case)  3) พิสูจน์ขั้นอุปนัย P(k) → P(k+1)",
    form: R`$$\big[P(b) \land \forall k \ge b\,\big(P(k) \Rightarrow P(k+1)\big)\big] \Rightarrow \forall n \ge b,\ P(n)$$`,
    leanPattern: "induction n with | zero => … | succ k ih => rw [Finset.sum_range_succ, ih]; ring",
    example: {
      title: "ตัวอย่างจากสไลด์: 1 + 2 + … + n = n(n+1)/2",
      statement: R`$2(0 + 1 + 2 + \cdots + n) = n(n+1)$ <span class="muted">(คูณ 2 เพื่อเลี่ยงการหารในจำนวนธรรมชาติ)</span>`,
      paper: [
        R`ขั้นฐาน $n = 0$: $0 = 0$`,
        R`ขั้นอุปนัย: $$\begin{aligned}2(\cdots + k + (k+1)) &= k(k+1) + 2(k+1) \\ &= (k+1)(k+2)\end{aligned}$$ ∎`
      ],
      prelude: [],
      lean: R`theorem sum_id (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp                      -- ขั้นฐาน
  | succ k ih =>                      -- ขั้นอุปนัย, ih คือ P(k)
    rw [Finset.sum_range_succ, mul_add, ih]
    ring`
    },
    exercises: [
      {
        id: "i1", source: "slide",
        title: "ผลบวกของจำนวนคี่",
        statement: R`$1 + 3 + 5 + \cdots + (2n - 1) = n^2$`,
        prelude: [],
        lean: R`theorem sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  sorry`,
        solution: R`  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring`,
        paper: [
          R`ขั้นฐาน: ผลบวกว่าง $$\begin{aligned} &= 0 \\ &= 0^2\end{aligned}$$`,
          R`ขั้นอุปนัย: $k^2 + (2k + 1) = (k+1)^2$ ∎`
        ],
        hints: ["จำนวนคี่ตัวถัดไปคือ 2k + 1", "k² + 2k + 1 = (k + 1)²"],
        leanHints: ["Finset.sum_range_succ แยกพจน์สุดท้ายออกจากผลบวก", "หลัง rw [Finset.sum_range_succ, ih] ใช้ ring"]
      },
      {
        id: "i2", source: "slide",
        title: "ผลบวกกำลังของ 2",
        statement: R`$1 + 2 + 2^2 + \cdots + 2^n = 2^{n+1} - 1$ <span class="muted">(ใน Lean ย้าย −1 ไปบวกอีกข้าง)</span>`,
        prelude: [],
        lean: R`theorem sum_two_pow (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), 2 ^ i + 1 = 2 ^ (n + 1) := by
  sorry`,
        solution: R`  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (k + 1)]
    linarith`,
        paper: [
          R`ขั้นฐาน $n = 0$: $1 + 1 = 2^1$`,
          R`ขั้นอุปนัย: $(2^{k+1} - 1) + 2^{k+1} = 2^{k+2} - 1$ ∎`
        ],
        hints: ["n เริ่มที่ 0", "2^(k+1) + 2^(k+1) = 2 · 2^(k+1)"],
        leanHints: ["pow_succ 2 (k + 1) : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2", "จากนั้น linarith ใช้ ih ได้เอง"]
      },
      {
        id: "i3", source: "slide",
        title: "n < 2ⁿ",
        statement: R`$n < 2^n$ สำหรับทุกจำนวนธรรมชาติ $n$`,
        prelude: [],
        lean: R`theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  sorry`,
        solution: R`  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have : 0 < 2 ^ k := by positivity
    linarith`,
        paper: [
          R`ขั้นฐาน: $0 < 1$`,
          R`ขั้นอุปนัย: $$\begin{aligned}k + 1 &< 2^k + 1 \\ &\le 2^k + 2^k \\ &= 2^{k+1}\end{aligned}$$ ∎`
        ],
        hints: ["บวก 1 ทั้งสองข้างของสมมติฐานอุปนัย", "1 ≤ 2^k"],
        leanHints: ["rw [pow_succ] เปลี่ยน 2^(k+1) เป็น 2^k * 2", "have : 0 < 2 ^ k := by positivity แล้ว linarith"]
      },
      {
        id: "i4", source: "slide",
        title: "2ⁿ < n! เมื่อ n ≥ 4",
        statement: R`$2^n < n!$ สำหรับทุกจำนวนเต็ม $n \ge 4$`,
        note: "หมายเหตุ: โจทย์ข้อนี้ในสไลด์ถูกตัดท้าย จึงเลือกโจทย์รูปแบบที่ใช้บ่อยสำหรับ “n ≥ ค่าเริ่มต้น”",
        prelude: [],
        lean: R`theorem two_pow_lt_factorial (n : ℕ) (hn : 4 ≤ n) : 2 ^ n < n.factorial := by
  sorry`,
        solution: R`  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos k]`,
        paper: [
          R`ขั้นฐาน $n = 4$: $16 < 24$`,
          R`ขั้นอุปนัย: $$\begin{aligned}2^{k+1} &= 2 \cdot 2^k \\ &< 2 \cdot k! \\ &< (k+1) \cdot k! \\ &= (k+1)!\end{aligned}$$ ∎`
        ],
        hints: ["ขั้นฐานคือ n = 4", "2 < k + 1 เมื่อ k ≥ 4"],
        leanHints: ["induction n, hn using Nat.le_induction with | base => … | succ k hk ih => …", "Nat.factorial_succ : (k + 1)! = (k + 1) * k!", "ปิดด้วย nlinarith [Nat.factorial_pos k]"]
      },
      {
        id: "i5", source: "extra",
        title: "n³ − n หารด้วย 3 ลงตัว",
        statement: R`$3 \mid n^3 - n$ สำหรับทุกจำนวนธรรมชาติ $n$`,
        prelude: [],
        lean: R`theorem three_dvd_cube_sub (n : ℕ) : (3 : ℤ) ∣ (n : ℤ) ^ 3 - n := by
  sorry`,
        solution: R`  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + (k : ℤ) ^ 2 + k, by push_cast; linear_combination hm⟩`,
        paper: [
          R`ขั้นฐาน: $0 - 0 = 0$`,
          R`ขั้นอุปนัย: $$\begin{aligned}(k+1)^3 - (k+1) &= (k^3 - k) + 3(k^2 + k) \\ &= 3m + 3(k^2 + k)\end{aligned}$$ ∎`
        ],
        hints: ["กระจาย (k+1)³", "จัดกลุ่มให้เห็น (k³ − k)"],
        leanHints: ["obtain ⟨m, hm⟩ := ih จะได้ hm : k³ − k = 3m", "push_cast แล้ว linear_combination hm"]
      }
    ]
  }
];

// แบบฝึกอุ่นเครื่องในหน้า "เริ่มต้นกับ Lean"
window.LEAN_WARMUP = {
  id: "w1", source: "extra",
  title: "อุ่นเครื่อง: การหารลงตัวถ่ายทอดได้",
  statement: R`ถ้า $a \mid b$ และ $b \mid c$ แล้ว $a \mid c$`,
  prelude: [],
  lean: R`theorem dvd_trans' (a b c : ℤ) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  sorry`,
  solution: R`  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k * l, by rw [hl, hk]; ring⟩`,
  paper: [R`$b = ak$, $c = bl$ ดังนั้น $c = a(kl)$ ∎`],
  hints: ["a ∣ b แปลว่า b = a * k"],
  leanHints: ["obtain ⟨k, hk⟩ := h1 จะได้ hk : b = a * k", "พยานของ a ∣ c คือ k * l"]
};

// แบบทดสอบ: เลือกวิธีพิสูจน์ที่เหมาะสมที่สุด
window.PROOF_QUIZ = [
  { q: R`ถ้า $n^2$ เป็นจำนวนคี่ แล้ว $n$ เป็นจำนวนคี่`, answer: "contrapositive",
    why: R`แย้งสลับที่ “ถ้า $n$ คู่ แล้ว $n^2$ คู่” พิสูจน์ได้ทันที` },
  { q: R`$1\cdot 2 + 2\cdot 3 + \cdots + n(n+1) = \dfrac{n(n+1)(n+2)}{3}$ ทุก $n \ge 1$`, answer: "induction",
    why: "ข้อความเกี่ยวกับผลบวกที่ขึ้นกับ n ทุกจำนวนนับ เหมาะกับอุปนัย" },
  { q: R`$\sqrt{3}$ เป็นจำนวนอตรรกยะ`, answer: "contradiction",
    why: "“อตรรกยะ” คือ “ไม่เป็นตรรกยะ” จึงสมมติว่าเป็นตรรกยะแล้วหาข้อขัดแย้ง" },
  { q: R`มีจำนวนเต็มบวก $n$ ที่ $n^2 = 2^n + 1$`, answer: "cases",
    why: R`ข้อความ ∃ ใช้ตัวอย่าง: $n = 3$ ได้ $9 = 8 + 1$` },
  { q: R`$|xy| = |x|\,|y|$ สำหรับทุกจำนวนจริง $x, y$`, answer: "cases",
    why: "ค่าสัมบูรณ์นิยามแยกกรณีตามเครื่องหมาย" },
  { q: R`ถ้า $a \mid b$ และ $b \mid c$ แล้ว $a \mid c$`, answer: "direct",
    why: R`แทนนิยาม $b = ak$, $c = bl$ จะได้ $c = a(kl)$ โดยตรง` },
  { q: R`“จำนวนเฉพาะทุกตัวเป็นจำนวนคี่” เป็นเท็จ`, answer: "cases",
    why: "หักล้างข้อความ ∀ ด้วยตัวอย่างค้าน: 2" },
  { q: R`ถ้า $x$ เป็นจำนวนอตรรกยะ แล้ว $1/x$ เป็นจำนวนอตรรกยะ`, answer: "contrapositive",
    why: R`แย้งสลับที่: ถ้า $1/x = p/q$ แล้ว $x = q/p$ เป็นตรรกยะ` }
];

// ลงทะเบียนบทที่ 3 ให้ตัวแสดงผล (assets/js/chapter.js)
window.CHAPTER_DATA.proofs = {
  id: "proofs", no: 3, title: "Proofs and Induction",
  sections: window.PROOF_SECTIONS,
  quiz: window.PROOF_QUIZ,
  quizTitle: "เลือกวิธีพิสูจน์",
  quizSubtitle: "แต่ละข้อความควรพิสูจน์ด้วยวิธีใดจึงเหมาะที่สุด",
  defs: window.PROOF_DEFS,
  tactics: window.LEAN_TACTICS,
  preludes: window.LEAN_PRELUDES,
  preludeNames: { parity: "IsEven, IsOdd, even_or_odd, not_even_iff_odd, not_odd_iff_even", square: "IsPerfectSquare" },
  warmup: window.LEAN_WARMUP
};
