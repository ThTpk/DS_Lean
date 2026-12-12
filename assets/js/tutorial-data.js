// Tutorial "ฝึกใช้ Lean ทีละขั้น" ของทุกบท
// แต่ละบท: vocab = ตารางตัวแปร/operation, items = ตัวอย่าง 3 ข้อพร้อมขั้นตอน
// สถานะ (goal) หลังแต่ละขั้นมาจากผลรันจริงบน Lean 4 Web เก็บไว้ใน tutorial-goals.js
(function () {
  const R = String.raw;

  const T = {
    // ═════════════════════════════ บทที่ 1 ═════════════════════════════
    intro: {
      subtitle: "ตัวแปร สมมติฐาน เป้าหมาย และคำสั่งพื้นฐาน",
      vocab: [
        ["(n : ℕ)", "ตัวแปร n เป็นจำนวนนับ 0, 1, 2, …", R`พิมพ์ <code>\N</code> · ใน ℕ <code>3 - 5 = 0</code> และ <code>7 / 2 = 3</code>`],
        ["(m : ℤ)", "ตัวแปรเป็นจำนวนเต็ม", R`พิมพ์ <code>\Z</code>`],
        ["(x : ℝ)", "ตัวแปรเป็นจำนวนจริง", R`พิมพ์ <code>\R</code> · หารได้ปกติ <code>(7 : ℝ) / 2 = 3.5</code>`],
        ["(p q : Prop)", "ตัวแปรเป็นประพจน์ (ข้อความจริง/เท็จ)", "ประกาศหลายตัวพร้อมกันได้"],
        ["(h : x > 2)", "สมมติฐานชื่อ <code>h</code> — สิ่งที่โจทย์ให้มา", "ใช้ชื่อ <code>h</code> อ้างถึงในบทพิสูจน์"],
        ["+  -  *  /  ^", "บวก ลบ คูณ หาร ยกกำลัง", "<code>2 * x + 1</code>, <code>n ^ 2</code> (ต้องเขียน * เสมอ)"],
        ["=  ≠  <  ≤  >  ≥", "เท่ากับ ไม่เท่ากับ และอสมการ", R`<code>\ne</code> <code>\le</code> <code>\ge</code>`],
        ["∧  ∨  ¬  →  ↔", "และ หรือ ไม่ ถ้า…แล้ว ก็ต่อเมื่อ", R`<code>\and</code> <code>\or</code> <code>\neg</code> <code>\to</code> <code>\iff</code>`],
        ["∀ x, P x   ∃ x, P x", "สำหรับทุก x / มี x อย่างน้อยหนึ่งตัว", R`<code>\all</code> <code>\ex</code>`],
        ["theorem ชื่อ (ตัวแปร) (สมมติฐาน) : เป้าหมาย := by", "โครงของทุกโจทย์", "บทพิสูจน์เขียนต่อจาก <code>by</code> บรรทัดละคำสั่ง เยื้อง 2 ช่อง"]
      ],
      items: [
        {
          title: "ใช้สมมติฐานพิสูจน์อสมการ",
          statement: R`ให้ $x \in \mathbb{R}$ ถ้า $x > 2$ แล้ว $2x + 1 > 5$`,
          covers: "ตัวแปรจำนวนจริง, สมมติฐาน, have, linarith",
          paper: [R`จาก $x > 2$ คูณด้วย 2: $2x > 4$`, R`บวก 1 ทั้งสองข้าง: $2x + 1 > 5$ ∎`],
          header: R`theorem tut_lin (x : ℝ) (h : x > 2) : 2 * x + 1 > 5 := by`,
          setup: "ประกาศตัวแปร <code>x : ℝ</code> และสมมติฐาน <code>h : x &gt; 2</code> — เป้าหมายคือข้อความหลัง <code>:</code> ตัวสุดท้าย",
          steps: [
            { code: "have h2 : 2 * x > 4 := by linarith", explain: "“จาก x &gt; 2 ได้ 2x &gt; 4” — <code>have</code> สร้างข้อเท็จจริงใหม่ชื่อ <code>h2</code> โดยพิสูจน์ด้วย <code>linarith</code> (ใช้ <code>h</code>)" },
            { code: "linarith", explain: "“บวก 1 ทั้งสองข้าง” — <code>linarith</code> รวมสมมติฐานเชิงเส้นแล้วปิดเป้าหมาย" }
          ]
        },
        {
          title: "∀ และ ∃ ซ้อนกัน",
          statement: R`ทุกจำนวนนับ $n$ มีจำนวนคู่ $m$ ที่มากกว่า $n$`,
          covers: "intro, use, constructor, omega, %",
          paper: [R`ให้ $n$ เป็นจำนวนนับใด ๆ`, R`เลือก $m = 2n + 2$`, R`$2n + 2 > n$ และ $2n + 2 = 2(n + 1)$ เป็นจำนวนคู่ ∎`],
          header: R`theorem tut_exists : ∀ n : ℕ, ∃ m : ℕ, m > n ∧ m % 2 = 0 := by`,
          setup: "ไม่มีสมมติฐาน เป้าหมายขึ้นต้นด้วย <code>∀</code> ตามด้วย <code>∃</code> และ <code>∧</code> — จัดการจากนอกเข้าใน",
          steps: [
            { code: "intro n", explain: "“ให้ n เป็นจำนวนนับใด ๆ” — <code>intro</code> ถอด <code>∀</code> ได้ตัวแปร <code>n</code>" },
            { code: "use 2 * n + 2", explain: "“เลือก m = 2n + 2” — <code>use</code> ใส่ค่าแทน <code>m</code> ใน <code>∃</code>" },
            { code: "constructor", explain: "เป้าหมายเป็น <code>∧</code> — แยกเป็นสองเป้าหมาย (case left / case right)" },
            { code: "· omega", explain: "เป้าหมายแรก <code>2 * n + 2 &gt; n</code> — <code>omega</code> พิสูจน์อสมการจำนวนนับ (· คือทำเป้าหมายแรก)" },
            { code: "· omega", explain: "เป้าหมายที่สอง <code>(2 * n + 2) % 2 = 0</code> — <code>omega</code> รู้จัก <code>%</code> ด้วย" }
          ]
        },
        {
          title: "แยก ∧ แล้วประกอบใหม่",
          statement: R`ถ้า $p \to q$ และ $p \land r$ แล้ว $q \land r$`,
          covers: "ตัวแปร Prop, obtain, constructor, exact, การใช้ →",
          paper: [R`จาก $p \land r$ ได้ $p$ และ $r$`, R`จาก $p$ และ $p \to q$ ได้ $q$`, R`ดังนั้น $q \land r$ ∎`],
          header: R`theorem tut_logic (p q r : Prop) (h1 : p → q) (h2 : p ∧ r) : q ∧ r := by`,
          setup: "ตัวแปรประพจน์ <code>p q r</code> สมมติฐาน <code>h1 : p → q</code> (เหมือนฟังก์ชันที่รับหลักฐานของ p แล้วให้หลักฐานของ q) และ <code>h2 : p ∧ r</code>",
          steps: [
            { code: "obtain ⟨hp, hr⟩ := h2", explain: "“จาก p ∧ r ได้ p และ r” — แยก <code>h2</code> เป็น <code>hp : p</code> และ <code>hr : r</code>" },
            { code: "constructor", explain: "แยกเป้าหมาย <code>q ∧ r</code> เป็น <code>q</code> และ <code>r</code>" },
            { code: "· exact h1 hp", explain: "“จาก p และ p → q ได้ q” — ป้อน <code>hp</code> ให้ <code>h1</code> ได้ <code>h1 hp : q</code>" },
            { code: "· exact hr", explain: "เป้าหมาย <code>r</code> ตรงกับ <code>hr</code> พอดี" }
          ]
        }
      ]
    },

    // ═════════════════════════════ บทที่ 2 ═════════════════════════════
    set: {
      subtitle: "เซต สมาชิก การดำเนินการของเซต และฟังก์ชัน",
      vocab: [
        ["{α : Type*}", "ชนิดของสมาชิก (เขียนทั่วไปได้กับสมาชิกทุกชนิด)", "วงเล็บปีกกา = Lean เดาให้เอง"],
        ["(A B : Set α)", "A, B เป็นเซตของสมาชิกชนิด α", "<code>Set ℕ</code>, <code>Set ℝ</code>"],
        ["x ∈ A   x ∉ A", "x เป็น / ไม่เป็นสมาชิกของ A", R`<code>\in</code> <code>\notin</code>`],
        ["A ∩ B   A ∪ B   A \\ B   Aᶜ", "อินเตอร์เซกชัน ยูเนียน ผลต่าง ส่วนเติมเต็ม", R`<code>\cap</code> <code>\cup</code> <code>\\</code> <code>\^c</code>`],
        ["A ⊆ B", "สับเซต: ∀ x, x ∈ A → x ∈ B", R`<code>\sub</code> · พิสูจน์ด้วย <code>intro x hx</code>`],
        ["A = B", "เซตเท่ากัน: ∀ x, x ∈ A ↔ x ∈ B", "พิสูจน์ด้วย <code>ext x</code>"],
        ["x ∈ A ∩ B", "คือ x ∈ A ∧ x ∈ B", "แยกด้วย <code>obtain ⟨hA, hB⟩ := hx</code>"],
        ["x ∈ A ∪ B", "คือ x ∈ A ∨ x ∈ B", "สร้างด้วย <code>left</code> / <code>right</code>"],
        ["R : α → α → Prop", "ความสัมพันธ์ — <code>R x y</code> คือ x R y", "ตัวอย่าง <code>ModThree a b</code>"],
        ["f : ℝ → ℝ   fun x => 2 * x + 1", "ฟังก์ชัน และการเขียนฟังก์ชันแบบไม่ตั้งชื่อ", R`<code>f x</code> คือค่า f(x) · <code>\to</code> <code>=></code>`],
        ["Function.Injective f", "หนึ่งต่อหนึ่ง: ∀ a b, f a = f b → a = b", "พิสูจน์ด้วย <code>intro a b h</code>"]
      ],
      items: [
        {
          title: "พิสูจน์สับเซต",
          statement: R`$A \cap B \subseteq A \cup B$`,
          covers: "Set, ∈, ∩, ∪, ⊆, intro, obtain, left",
          paper: [R`ให้ $x \in A \cap B$ จะได้ $x \in A$ และ $x \in B$`, R`เพราะ $x \in A$ จึง $x \in A \cup B$ ∎`],
          header: R`theorem tut_inter_sub_union {α : Type*} (A B : Set α) : A ∩ B ⊆ A ∪ B := by`,
          setup: "ตัวแปรเป็นเซต <code>A B : Set α</code> เป้าหมายคือ <code>⊆</code> ซึ่งแท้จริงคือ “∀ x, x ∈ A ∩ B → x ∈ A ∪ B”",
          steps: [
            { code: "intro x hx", explain: "“ให้ x ∈ A ∩ B” — ได้ตัวแปร <code>x</code> และสมมติฐาน <code>hx</code>" },
            { code: "obtain ⟨hA, hB⟩ := hx", explain: "“จะได้ x ∈ A และ x ∈ B” — สมาชิกของ ∩ คือ ∧ จึงแยกได้" },
            { code: "left", explain: "สมาชิกของ ∪ คือ ∨ — เลือกพิสูจน์ข้างซ้าย <code>x ∈ A</code>" },
            { code: "exact hA", explain: "ตรงกับ <code>hA</code> พอดี" }
          ]
        },
        {
          title: "พิสูจน์เซตเท่ากัน",
          statement: R`$A \cap B = B \cap A$`,
          covers: "ext, simp only, ↔, constructor, h.1 / h.2",
          paper: [R`พิสูจน์ว่าทุก $x$: $x \in A \cap B \iff x \in B \cap A$`, R`($\Rightarrow$) ถ้า $x \in A$ และ $x \in B$ แล้ว $x \in B$ และ $x \in A$`, R`($\Leftarrow$) ทำเหมือนกัน ∎`],
          header: R`theorem tut_inter_comm {α : Type*} (A B : Set α) : A ∩ B = B ∩ A := by`,
          setup: "เป้าหมายคือเซตเท่ากัน — วิธีมาตรฐานคือเทียบสมาชิกทีละตัว",
          steps: [
            { code: "ext x", explain: "“พิสูจน์ว่าทุก x อยู่ในเซตซ้ายก็ต่อเมื่ออยู่ในเซตขวา” — ได้เป้าหมาย <code>↔</code>" },
            { code: "simp only [Set.mem_inter_iff]", explain: "แปลง <code>x ∈ A ∩ B</code> เป็น <code>x ∈ A ∧ x ∈ B</code> ให้เห็นตรรกะชัดเจน" },
            { code: "constructor", explain: "แยก <code>↔</code> เป็นสองทิศ: (→) และ (←)" },
            { code: "· intro h\n  exact ⟨h.2, h.1⟩", explain: "(→) <code>h : x ∈ A ∧ x ∈ B</code> — <code>h.1</code> คือส่วนแรก <code>h.2</code> คือส่วนที่สอง แล้วสลับประกอบด้วย <code>⟨ , ⟩</code>" },
            { code: "· intro h\n  exact ⟨h.2, h.1⟩", explain: "(←) ทำแบบเดียวกัน" }
          ]
        },
        {
          title: "ฟังก์ชันหนึ่งต่อหนึ่ง",
          statement: R`$f(x) = 2x + 1$ บน $\mathbb{R}$ เป็นฟังก์ชันหนึ่งต่อหนึ่ง`,
          covers: "fun, Function.Injective, simp only at, linarith",
          paper: [R`สมมติ $f(a) = f(b)$ คือ $2a + 1 = 2b + 1$`, R`ลบ 1 แล้วหารด้วย 2 ได้ $a = b$ ∎`],
          header: R`theorem tut_inj : Function.Injective (fun x : ℝ => 2 * x + 1) := by`,
          setup: "ฟังก์ชันเขียนแบบไม่ตั้งชื่อ <code>fun x : ℝ =&gt; 2 * x + 1</code> และ <code>Function.Injective f</code> หมายถึง ∀ a b, f a = f b → a = b",
          steps: [
            { code: "intro a b h", explain: "“สมมติ f(a) = f(b)” — ได้ <code>a b</code> และ <code>h</code>" },
            { code: "simp only at h", explain: "แทนค่า a, b ลงในฟังก์ชัน (β-reduction) ให้ <code>h</code> อ่านง่าย" },
            { code: "linarith", explain: "“ลบ 1 แล้วหารด้วย 2” — <code>linarith</code> แก้สมการเชิงเส้นให้" }
          ]
        }
      ]
    },

    // ═════════════════════════════ บทที่ 3 ═════════════════════════════
    proofs: {
      subtitle: "นิยามจำนวนคู่/คี่, พยานของ ∃, ข้อขัดแย้ง และอุปนัย",
      vocab: [
        ["(n : ℤ)", "ตัวแปรจำนวนเต็ม", R`พิมพ์ <code>\Z</code>`],
        ["IsEven n", "n เป็นจำนวนคู่ := ∃ k, n = 2 * k", "นิยามที่ให้ไว้ในโค้ด"],
        ["IsOdd n", "n เป็นจำนวนคี่ := ∃ k, n = 2 * k + 1", "นิยามที่ให้ไว้ในโค้ด"],
        ["unfold IsEven", "เปิดนิยามในเป้าหมาย", "<code>unfold IsEven at h</code> เปิดในสมมติฐาน"],
        ["obtain ⟨k, hk⟩ := h", "ดึงพยาน k จาก h : ∃ k, …", "“ให้ n = 2k”"],
        ["use e", "เสนอพยานสำหรับเป้าหมาย ∃", "“เลือก k = …”"],
        ["rw [hk]", "แทนค่าตามสมการ hk ในเป้าหมาย", "<code>rw [← hk]</code> แทนจากขวาไปซ้าย"],
        ["ring", "พิสูจน์สมการพหุนามที่จัดรูปแล้วเท่ากัน", "“กระจายแล้วเท่ากัน”"],
        ["omega", "แก้สมการ/อสมการเชิงเส้นของ ℕ ℤ (หาข้อขัดแย้งได้)", "“2a = 2b + 1 เป็นไปไม่ได้”"],
        ["∑ i ∈ Finset.range n, f i", "ผลบวก f(0) + … + f(n−1)", R`<code>\sum</code>`],
        ["induction n", "อุปนัยเชิงคณิตศาสตร์บน n : ℕ", "ได้กรณี <code>zero</code> และ <code>succ</code>"]
      ],
      items: [
        {
          title: "การพิสูจน์ตรง: คู่ + คู่ = คู่",
          statement: R`ถ้า $a$ และ $b$ เป็นจำนวนคู่ แล้ว $a + b$ เป็นจำนวนคู่`,
          covers: "obtain, unfold, use, rw, ring",
          prelude: ["parity"],
          paper: [R`ให้ $a = 2k$ และ $b = 2l$`, R`ต้องการ $a + b = 2(\text{บางจำนวน})$ เลือก $k + l$`, R`$$\begin{aligned}a + b &= 2k + 2l \\ &= 2(k + l)\end{aligned}$$ ∎`],
          header: R`theorem tut_even_add (a b : ℤ) (ha : IsEven a) (hb : IsEven b) : IsEven (a + b) := by`,
          setup: "สมมติฐาน <code>ha hb</code> และเป้าหมายใช้นิยาม <code>IsEven</code> ที่อยู่ส่วนบนของไฟล์",
          steps: [
            { code: "obtain ⟨k, hk⟩ := ha", explain: "“ให้ a = 2k” — <code>IsEven a</code> คือ ∃ จึงดึงพยาน <code>k</code> ได้" },
            { code: "obtain ⟨l, hl⟩ := hb", explain: "“ให้ b = 2l”" },
            { code: "unfold IsEven", explain: "เปิดนิยามในเป้าหมาย ให้เห็นว่าต้องหา k" },
            { code: "use k + l", explain: "“เลือก k + l”" },
            { code: "rw [hk, hl]", explain: "แทน a และ b ด้วย 2k และ 2l" },
            { code: "ring", explain: "“2k + 2l = 2(k + l)” — จัดรูปพหุนาม" }
          ]
        },
        {
          title: "การพิสูจน์โดยข้อขัดแย้ง",
          statement: R`ไม่มีจำนวนเต็มที่เป็นทั้งจำนวนคู่และจำนวนคี่`,
          covers: "¬ คือ → False, intro, obtain ซ้อน, omega",
          prelude: ["parity"],
          paper: [R`สมมติ (เพื่อหาข้อขัดแย้ง) $n = 2a$ และ $n = 2b + 1$`, R`ได้ $2a = 2b + 1$ ซ้ายคู่ ขวาคี่ ขัดแย้ง ∎`],
          header: R`theorem tut_not_even_odd (n : ℤ) : ¬ (IsEven n ∧ IsOdd n) := by`,
          setup: "เป้าหมาย <code>¬ P</code> ใน Lean คือ <code>P → False</code> — จึงเริ่มด้วยการสมมติ P",
          steps: [
            { code: "intro h", explain: "“สมมติว่า n เป็นทั้งคู่และคี่” — เป้าหมายกลายเป็น <code>False</code> (หาข้อขัดแย้ง)" },
            { code: "obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h", explain: "แยก ∧ และ ∃ ทั้งสองชั้นในบรรทัดเดียว" },
            { code: "omega", explain: "“2a = 2b + 1 เป็นไปไม่ได้” — omega พบข้อขัดแย้งจาก <code>ha hb</code>" }
          ]
        },
        {
          title: "อุปนัยเชิงคณิตศาสตร์",
          statement: R`$1 + 3 + 5 + \cdots + (2n - 1) = n^2$`,
          covers: "∑, induction, simp, rename_i, Finset.sum_range_succ",
          paper: [
            R`ขั้นฐาน $n = 0$: ผลบวกว่างเป็น $0 = 0^2$`,
            R`ขั้นอุปนัย: สมมติ $\sum_{i<k}(2i+1) = k^2$`,
            R`$$\begin{aligned}\sum_{i<k+1}(2i+1) &= k^2 + (2k + 1) \\ &= (k + 1)^2\end{aligned}$$ ∎`
          ],
          header: R`theorem tut_sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by`,
          setup: "<code>Finset.range n</code> = {0, …, n − 1} ดังนั้นผลบวกคือจำนวนคี่ n ตัวแรก",
          steps: [
            { code: "induction n", explain: "เริ่มอุปนัย — ได้สองเป้าหมาย: <code>zero</code> (ขั้นฐาน) และ <code>succ</code> (ขั้นอุปนัย)" },
            { code: "· simp", explain: "ขั้นฐาน: ผลบวกบนเซตว่าง = 0 = 0² — simp คำนวณให้" },
            { code: "rename_i k ih", explain: "ตั้งชื่อตัวแปร <code>k</code> และสมมติฐานอุปนัย <code>ih</code> (Lean ตั้งชื่อเป็น n✝ ไว้ก่อน)" },
            { code: "rw [Finset.sum_range_succ, ih]", explain: "แยกพจน์สุดท้ายออก: ∑_{i&lt;k+1} = ∑_{i&lt;k} + (2k + 1) แล้วแทนด้วย <code>ih</code>" },
            { code: "ring", explain: "“k² + (2k + 1) = (k + 1)²”" }
          ]
        }
      ]
    },

    // ═════════════════════════════ บทที่ 4 ═════════════════════════════
    number: {
      subtitle: "การหารลงตัว เศษ จำนวนเฉพาะ ห.ร.ม. และการสมภาค",
      vocab: [
        ["a ∣ b", "a หาร b ลงตัว := ∃ c, b = a * c", R`พิมพ์ <code>\mid</code> (ไม่ใช่ | บนแป้นพิมพ์)`],
        ["a % n", "เศษจากการหาร a ด้วย n", "<code>17 % 5 = 2</code>"],
        ["a / n", "ผลหาร (ปัดลง) ใน ℕ และ ℤ", "<code>17 / 5 = 3</code>"],
        ["Nat.Prime p", "p เป็นจำนวนเฉพาะ", "<code>norm_num</code> ตรวจจำนวนที่ให้มาได้"],
        ["Nat.gcd a b", "ห.ร.ม. ของ a และ b", "<code>Int.gcd</code> สำหรับจำนวนเต็ม"],
        ["a ≡ b [ZMOD n]", "a สมภาคกับ b มอดุโล n := a % n = b % n", R`พิมพ์ <code>\equiv</code> · เปิดด้วย <code>unfold Int.ModEq</code>`],
        ["Int.add_emod", "(a + b) % n = (a % n + b % n) % n", "ใช้กับ <code>rw</code> · มี <code>Int.mul_emod</code> เช่นกัน"],
        ["refine ⟨?_, ?_, ?_⟩", "แยกเป้าหมาย ∧ หลายชั้นในครั้งเดียว", "แต่ละ <code>?_</code> คือเป้าหมายย่อย"]
      ],
      items: [
        {
          title: "ผลรวมเชิงเส้นของจำนวนที่ถูกหาร",
          statement: R`ถ้า $a \mid b$ และ $a \mid c$ แล้ว $a \mid 2b + 3c$`,
          covers: "∣, obtain, use, rw, ring",
          paper: [R`ให้ $b = ak$ และ $c = al$`, R`$$\begin{aligned}2b + 3c &= 2ak + 3al \\ &= a(2k + 3l)\end{aligned}$$ ∎`],
          header: R`theorem tut_dvd_lin (a b c : ℤ) (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ 2 * b + 3 * c := by`,
          setup: "<code>a ∣ b</code> แท้จริงคือ ∃ k, b = a * k จึงใช้ <code>obtain</code> และ <code>use</code> ได้",
          steps: [
            { code: "obtain ⟨k, hk⟩ := h1", explain: "“ให้ b = ak”" },
            { code: "obtain ⟨l, hl⟩ := h2", explain: "“ให้ c = al”" },
            { code: "use 2 * k + 3 * l", explain: "“เลือกผลหาร 2k + 3l”" },
            { code: "rw [hk, hl]", explain: "แทน b และ c" },
            { code: "ring", explain: "“2ak + 3al = a(2k + 3l)”" }
          ]
        },
        {
          title: "การสมภาคบวกค่าเดียวกันได้",
          statement: R`ถ้า $a \equiv b \pmod n$ แล้ว $a + c \equiv b + c \pmod n$`,
          covers: "≡ [ZMOD n], unfold at h ⊢, rw กับ Int.add_emod, rw ←",
          paper: [R`$a \bmod n = b \bmod n$`, R`$$\begin{aligned}(a + c) \bmod n &= ((a \bmod n) + (c \bmod n)) \bmod n \\ &= ((b \bmod n) + (c \bmod n)) \bmod n \\ &= (b + c) \bmod n\end{aligned}$$ ∎`],
          header: R`theorem tut_mod_add (a b c n : ℤ) (h : a ≡ b [ZMOD n]) : a + c ≡ b + c [ZMOD n] := by`,
          setup: "ทั้งสมมติฐานและเป้าหมายเป็นการสมภาค — เปิดนิยามเป็นเรื่องของเศษ <code>%</code>",
          steps: [
            { code: "unfold Int.ModEq at h ⊢", explain: "เปิดนิยามทั้งใน <code>h</code> และในเป้าหมาย (<code>⊢</code>)" },
            { code: "rw [Int.add_emod]", explain: "เขียน (a + c) % n เป็น (a % n + c % n) % n" },
            { code: "rw [h]", explain: "แทน a % n ด้วย b % n ตามสมมติฐาน" },
            { code: "rw [← Int.add_emod]", explain: "ใช้สูตรเดิมย้อนกลับ (<code>←</code>) ได้ (b + c) % n ทั้งสองข้าง rw ปิดเป้าหมายให้เอง" }
          ]
        },
        {
          title: "คำนวณหลายข้อพร้อมกัน",
          statement: R`$\gcd(84, 36) = 12$, $37$ เป็นจำนวนเฉพาะ และ $2^{10} \bmod 7 = 2$`,
          covers: "Nat.gcd, Nat.Prime, %, refine, norm_num, decide",
          paper: [R`$84 = 2 \cdot 36 + 12$, $36 = 3 \cdot 12$ จึง $\gcd = 12$`, R`37 ไม่หารด้วย 2, 3, 5 ลงตัว ($\sqrt{37} < 7$)`, R`$$\begin{aligned}2^{10} &= 1024 \\ &= 7 \cdot 146 + 2\end{aligned}$$ ∎`],
          header: R`theorem tut_compute : Nat.gcd 84 36 = 12 ∧ Nat.Prime 37 ∧ 2 ^ 10 % 7 = 2 := by`,
          setup: "เป้าหมายเป็น ∧ สามส่วน (∧ จับกลุ่มทางขวา: A ∧ (B ∧ C))",
          steps: [
            { code: "refine ⟨?_, ?_, ?_⟩", explain: "แยกเป็นสามเป้าหมายในบรรทัดเดียว" },
            { code: "· norm_num", explain: "ห.ร.ม. — <code>norm_num</code> คำนวณ <code>Nat.gcd</code> ได้" },
            { code: "· norm_num", explain: "จำนวนเฉพาะ — <code>norm_num</code> ตรวจ <code>Nat.Prime</code>" },
            { code: "· decide", explain: "เศษ — <code>decide</code> คำนวณ 2¹⁰ % 7 ตรง ๆ" }
          ]
        }
      ]
    },

    // ═════════════════════════════ บทที่ 5 ═════════════════════════════
    counting: {
      subtitle: "เซตจำกัด จำนวนสมาชิก ผลคูณคาร์ทีเซียน และหลักรังนกพิราบ",
      vocab: [
        ["(A : Finset ℕ)", "A เป็นเซตจำกัด", "<code>({1, 2, 3} : Finset ℕ)</code>"],
        ["A.card", "จำนวนสมาชิก |A|", "Infoview อาจแสดงเป็น <code>#A</code>"],
        ["Finset.range n   Finset.Icc a b", "{0, …, n − 1} และ {a, …, b}", "ใช้เป็นเซตของจำนวนที่จะนับ"],
        ["A.filter (fun n => P n)", "สมาชิกของ A ที่สอดคล้องกับ P", "Infoview แสดงเป็น <code>{n ∈ A | P n}</code>"],
        ["A ×ˢ B", "ผลคูณคาร์ทีเซียน (คู่อันดับ)", R`พิมพ์ <code>\times</code> แล้ว <code>\^s</code>`],
        ["A ∪ B   A ∩ B   Disjoint A B", "ยูเนียน อินเตอร์เซกชัน ไม่มีสมาชิกร่วม", R`<code>\cup</code> <code>\cap</code>`],
        ["Nat.factorial n   Nat.choose n k", "n!  และ  C(n, k)", "<code>decide</code> คำนวณจำนวนเล็ก ๆ ได้"],
        ["Fin n", "ชนิดที่มีสมาชิก n ตัว {0, …, n − 1}", "<code>Fintype.card (Fin n) = n</code>"],
        ["f : Fin 5 → Fin 4", "ฟังก์ชันจากนก 5 ตัวไปรัง 4 รัง", "ใช้กับหลักรังนกพิราบ"],
        ["have h := ทฤษฎีบท …", "นำทฤษฎีบทมาเป็นสมมติฐาน แล้ว rw / omega ต่อ", "เช่น <code>Finset.card_union_add_card_inter</code>"]
      ],
      items: [
        {
          title: "หลักการคูณ",
          statement: R`ถ้า $|A| = 4$ และ $|B| = 5$ แล้ว $|A \times B| = 20$`,
          covers: "Finset, card, ×ˢ, rw ด้วยทฤษฎีบทและสมมติฐาน",
          paper: [R`$|A \times B| = |A| \cdot |B|$`, R`$$\begin{aligned} &= 4 \cdot 5 \\ &= 20\end{aligned}$$ ∎`],
          header: R`theorem tut_prod (A B : Finset ℕ) (hA : A.card = 4) (hB : B.card = 5) : (A ×ˢ B).card = 20 := by`,
          setup: "ตัวแปรเป็นเซตจำกัด <code>A B</code> และสมมติฐานบอกขนาดของแต่ละเซต",
          steps: [
            { code: "rw [Finset.card_product]", explain: "“|A × B| = |A| · |B|” — ทฤษฎีบทใน Mathlib" },
            { code: "rw [hA, hB]", explain: "แทนขนาด 4 และ 5 แล้ว rw ตรวจ 4 * 5 = 20 ให้เอง" }
          ]
        },
        {
          title: "หลักการเพิ่มเข้าตัดออก",
          statement: R`ถ้า $|A| = 10$, $|B| = 7$ และ $|A \cap B| = 3$ แล้ว $|A \cup B| = 14$`,
          covers: "have := ทฤษฎีบท, rw … at h, omega",
          paper: [R`$|A \cup B| + |A \cap B| = |A| + |B|$`, R`$|A \cup B| + 3 = 17$ จึง $|A \cup B| = 14$ ∎`],
          header: R`theorem tut_union (A B : Finset ℕ) (hA : A.card = 10) (hB : B.card = 7) (hAB : (A ∩ B).card = 3) : (A ∪ B).card = 14 := by`,
          setup: "ไม่มีทฤษฎีบทที่ตรงกับเป้าหมาย — ดึงสูตรมาเป็นสมมติฐานแล้วคำนวณ",
          steps: [
            { code: "have h := Finset.card_union_add_card_inter A B", explain: "ได้สูตร |A ∪ B| + |A ∩ B| = |A| + |B| เป็นสมมติฐาน <code>h</code>" },
            { code: "rw [hA, hB, hAB] at h", explain: "แทนค่าที่รู้ลงใน <code>h</code> (ใช้ <code>at h</code>)" },
            { code: "omega", explain: "“|A ∪ B| + 3 = 17 ดังนั้น |A ∪ B| = 14”" }
          ]
        },
        {
          title: "หลักรังนกพิราบ",
          statement: R`ใส่นก 5 ตัวลงรัง 4 รัง จะมีนก 2 ตัวอยู่รังเดียวกัน`,
          covers: "Fin, ฟังก์ชัน, Fintype.card, have … := by simp, exact ทฤษฎีบท",
          paper: [R`จำนวนรัง $4 <$ จำนวนนก $5$`, R`โดยหลักรังนกพิราบ มีนก $a \neq b$ ที่ $f(a) = f(b)$ ∎`],
          header: R`theorem tut_pigeon (f : Fin 5 → Fin 4) : ∃ a b, a ≠ b ∧ f a = f b := by`,
          setup: "<code>f</code> ส่งนกแต่ละตัว (Fin 5) ไปยังรังของมัน (Fin 4)",
          steps: [
            { code: "have hcard : Fintype.card (Fin 4) < Fintype.card (Fin 5) := by simp", explain: "“4 &lt; 5” — เตรียมเงื่อนไขของทฤษฎีบท" },
            { code: "exact Fintype.exists_ne_map_eq_of_card_lt f hcard", explain: "อ้างหลักรังนกพิราบใน Mathlib โดยใส่ <code>f</code> และ <code>hcard</code>" }
          ]
        }
      ]
    },

    // ═════════════════════════════ บทที่ 6 ═════════════════════════════
    probability: {
      subtitle: "ปริภูมิตัวอย่าง เหตุการณ์ และการคำนวณความน่าจะเป็นด้วย ℚ",
      vocab: [
        ["ℚ", "จำนวนตรรกยะ — ค่าความน่าจะเป็นในบทนี้", R`พิมพ์ <code>\Q</code> · <code>(1 / 6 : ℚ)</code>`],
        ["twoDice   cardDeck   threeBits", "ปริภูมิตัวอย่าง (เซตจำกัดของผลลัพธ์)", "นิยามไว้ในโค้ด"],
        ["d.1   d.2", "ลูกเต๋าลูกแรก / ลูกที่สอง ของผลลัพธ์ d = (d.1, d.2)", "คู่อันดับ"],
        ["fun d => d.1 + d.2 = 7", "เหตุการณ์ = เงื่อนไขบนผลลัพธ์", "“ผลรวมเป็น 7”"],
        ["prob S A", "P(A) = |A| / |S|", "นิยามในโค้ด"],
        ["condProb S A B", "P(A | B) = P(A ∩ B) / P(B)", "เปิดด้วย <code>unfold condProb</code>"],
        ["prob_eq _ _ nA N (by decide) (by decide)", "ทฤษฎีบท: ถ้า |A| = nA และ |S| = N แล้ว P(A) = nA / N", "<code>decide</code> นับยืนยันให้"],
        ["norm_num", "ทำเศษส่วนให้อยู่ในรูปอย่างต่ำ / เปรียบเทียบ", "<code>(6 : ℚ) / 36 = 1 / 6</code>"],
        ["field_simp", "คูณตัวส่วนออก (ต้องรู้ว่าตัวส่วน ≠ 0)", "ใช้ในทฤษฎีบททั่วไป"]
      ],
      items: [
        {
          title: "คำนวณความน่าจะเป็น",
          statement: R`ทอดลูกเต๋าสองลูก $P(\text{ผลรวมเป็นเลขคู่}) = \tfrac{1}{2}$`,
          covers: "เหตุการณ์แบบ fun, %, prob_eq, norm_num",
          prelude: ["prob"],
          paper: [R`$N = 36$`, R`ผลรวมคู่: คู่+คู่ ($9$) หรือ คี่+คี่ ($9$) รวม $n_A = 18$`, R`$$\begin{aligned}P &= 18/36 \\ &= 1/2\end{aligned}$$ ∎`],
          header: R`theorem tut_dice_even : prob twoDice (fun d => (d.1 + d.2) % 2 = 0) = 1 / 2 := by`,
          setup: "เหตุการณ์เขียนเป็นเงื่อนไข <code>fun d =&gt; (d.1 + d.2) % 2 = 0</code> บนผลลัพธ์ <code>d</code>",
          steps: [
            { code: "rw [prob_eq _ _ 18 36 (by decide) (by decide)]", explain: "“นับได้ 18 จาก 36” — ใส่ตัวเลขที่นับบนกระดาษ ให้ <code>decide</code> ตรวจการนับ" },
            { code: "norm_num", explain: "“18/36 = 1/2”" }
          ]
        },
        {
          title: "ความน่าจะเป็นแบบมีเงื่อนไข",
          statement: R`ทอดลูกเต๋าสองลูก ถ้ารู้ว่ามีลูกใดลูกหนึ่งขึ้น 5 ความน่าจะเป็นที่ผลรวมเป็น 10 คือ $\tfrac{1}{11}$`,
          covers: "condProb, unfold, ∨ ในเหตุการณ์, rw สองครั้ง",
          prelude: ["prob"],
          paper: [R`$B$ = มีลูกขึ้น 5: $6 + 6 - 1 = 11$ ผลลัพธ์`, R`$A \cap B$ = ผลรวม 10 และมี 5: มีแค่ $(5, 5)$`, R`$$\begin{aligned}P(A \mid B) &= \dfrac{1/36}{11/36} \\ &= \dfrac{1}{11}\end{aligned}$$ ∎`],
          header: R`theorem tut_cond : condProb twoDice (fun d => d.1 + d.2 = 10) (fun d => d.1 = 5 ∨ d.2 = 5) = 1 / 11 := by`,
          setup: "<code>condProb S A B</code> คือ P(A | B) — A ใส่ก่อน B",
          steps: [
            { code: "unfold condProb", explain: "เปิดนิยาม: P(A ∩ B) / P(B)" },
            { code: "rw [prob_eq _ _ 1 36 (by decide) (by decide)]", explain: "ตัวเศษ: |A ∩ B| = 1 (rw แทนตัวที่เจอก่อน)" },
            { code: "rw [prob_eq _ _ 11 36 (by decide) (by decide)]", explain: "ตัวส่วน: |B| = 11" },
            { code: "norm_num", explain: "“(1/36) / (11/36) = 1/11”" }
          ]
        },
        {
          title: "ทฤษฎีบททั่วไปจากนิยาม",
          statement: R`$P(A \cap B) = P(B \cap A)$ สำหรับเหตุการณ์ใด ๆ`,
          covers: "ตัวแปรชนิดทั่วไป {Ω}, Finset Ω, unfold, simp only",
          prelude: ["prob"],
          paper: [R`$A \cap B$ และ $B \cap A$ เป็นเซตเดียวกัน จึงมีจำนวนสมาชิกเท่ากัน ∎`],
          header: R`theorem tut_and_comm {Ω : Type*} (S : Finset Ω) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] : prob S (fun x => A x ∧ B x) = prob S (fun x => B x ∧ A x) := by`,
          setup: "<code>Ω</code> คือชนิดของผลลัพธ์ใด ๆ, <code>A B : Ω → Prop</code> คือเหตุการณ์ และ <code>[DecidablePred A]</code> บอกว่าตรวจได้ว่าผลลัพธ์อยู่ใน A หรือไม่ (จำเป็นสำหรับการนับ)",
          steps: [
            { code: "unfold prob", explain: "เปิดนิยาม P = |filter| / |S| ทั้งสองข้าง" },
            { code: "simp only [and_comm]", explain: "สลับ A x ∧ B x เป็นรูปเดียวกัน ทั้งสองข้างจึงเท่ากัน" }
          ]
        }
      ]
    },

    // ═════════════════════════════ บทที่ 7 ═════════════════════════════
    logic: {
      subtitle: "ตัวแปรประพจน์ ตัวเชื่อม และกฎการอนุมานในรูป tactic",
      vocab: [
        ["(p q r : Prop)", "ตัวแปรประพจน์", "ค่าความจริงไม่ทราบ — บทพิสูจน์ต้องใช้ได้ทุกกรณี"],
        ["hp : p", "หลักฐานว่า p จริง", "ชื่อขึ้นต้นด้วย h เป็นธรรมเนียม"],
        ["p → q", "ถ้า p แล้ว q — <code>h hp : q</code> คือ Modus Ponens", R`<code>\to</code>`],
        ["¬ p", "นิเสธ — แท้จริงคือ p → False", R`<code>\neg</code>`],
        ["p ∧ q", "และ — สร้าง <code>⟨hp, hq⟩</code> / แยก <code>obtain ⟨hp, hq⟩ := h</code>", R`<code>\and</code>`],
        ["p ∨ q", "หรือ — สร้าง <code>left</code>/<code>right</code> / แยก <code>rcases h with hp | hq</code>", R`<code>\or</code>`],
        ["p ↔ q", "ก็ต่อเมื่อ — สร้างด้วย <code>constructor</code> (สองทิศ)", R`<code>\iff</code>`],
        ["False", "ข้อขัดแย้ง — <code>absurd hp hnp</code> พิสูจน์อะไรก็ได้จาก p และ ¬p", "<code>exfalso</code> เปลี่ยนเป้าหมายเป็น False"],
        ["by_contra h", "สมมติตรงข้ามกับเป้าหมาย แล้วหาข้อขัดแย้ง", "Reductio ad absurdum"]
      ],
      items: [
        {
          title: "Modus Tollens",
          statement: R`$p \to q,\ \neg q \ \vdash\ \neg p$`,
          covers: "¬ เป็น →, intro, have, การป้อนหลักฐานให้ →",
          paper: [R`สมมติ $p$`, R`จาก $p \to q$ (MP) ได้ $q$`, R`ขัดกับ $\neg q$ ดังนั้น $\neg p$ ∎`],
          header: R`theorem tut_mt (p q : Prop) (h : p → q) (hnq : ¬ q) : ¬ p := by`,
          setup: "ข้อตั้ง (premise) เป็นสมมติฐาน <code>h hnq</code> และผลสรุปคือเป้าหมาย <code>¬ p</code>",
          steps: [
            { code: "intro hp", explain: "เป้าหมาย ¬p คือ p → False — “สมมติ p”" },
            { code: "have hq : q := h hp", explain: "Modus Ponens: ป้อน <code>hp</code> ให้ <code>h</code> ได้ <code>q</code>" },
            { code: "exact hnq hq", explain: "<code>hnq : q → False</code> ป้อน <code>hq</code> ได้ False — ข้อขัดแย้ง" }
          ]
        },
        {
          title: "Disjunctive Syllogism (แยกกรณี)",
          statement: R`$p \lor q,\ \neg p \ \vdash\ q$`,
          covers: "rcases แยก ∨, absurd",
          paper: [R`กรณี $p$: ขัดกับ $\neg p$ จึงสรุปอะไรก็ได้ รวมถึง $q$`, R`กรณี $q$: ได้ $q$ ทันที ∎`],
          header: R`theorem tut_ds (p q : Prop) (h1 : p ∨ q) (h2 : ¬ p) : q := by`,
          setup: "สมมติฐาน <code>h1</code> เป็น ∨ — ต้องพิจารณาทั้งสองกรณี",
          steps: [
            { code: "rcases h1 with hp | hq", explain: "แยกกรณี: (inl) มี <code>hp : p</code> และ (inr) มี <code>hq : q</code>" },
            { code: "· exact absurd hp h2", explain: "กรณีแรก: p กับ ¬p ขัดกัน — <code>absurd</code> สรุปเป้าหมายใดก็ได้" },
            { code: "· exact hq", explain: "กรณีที่สอง: ได้ q ตรง ๆ" }
          ]
        },
        {
          title: "กฎของเดอมอร์แกน (สมมูล)",
          statement: R`$\neg(p \lor q) \iff \neg p \land \neg q$`,
          covers: "↔, constructor, ⟨ , ⟩, fun, Or.inl / Or.inr, rintro",
          paper: [
            R`($\Rightarrow$) ถ้า $p$ จริงจะได้ $p \lor q$ ขัดแย้ง จึง $\neg p$ ทำนองเดียวกัน $\neg q$`,
            R`($\Leftarrow$) สมมติ $p \lor q$ แยกกรณี แต่ละกรณีขัดกับ $\neg p$ หรือ $\neg q$ ∎`
          ],
          header: R`theorem tut_demorgan (p q : Prop) : ¬ (p ∨ q) ↔ ¬ p ∧ ¬ q := by`,
          setup: "ไม่มีข้อตั้ง — เป็นสัจนิรันดร์ (tautology) ที่ต้องพิสูจน์ทั้งสองทิศ",
          steps: [
            { code: "constructor", explain: "แยก ↔ เป็น (mp) ซ้าย → ขวา และ (mpr) ขวา → ซ้าย" },
            { code: "· intro h\n  exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩", explain: "(→) ¬p คือฟังก์ชันจาก p ไป False: รับ <code>hp</code> แล้วสร้าง p ∨ q ด้วย <code>Or.inl hp</code> ป้อนให้ <code>h</code>" },
            { code: "· rintro ⟨hnp, hnq⟩ h\n  rcases h with hp | hq\n  · exact hnp hp\n  · exact hnq hq", explain: "(←) แยก ∧ และสมมติ <code>h : p ∨ q</code> ด้วย <code>rintro</code> แล้วแยกกรณี แต่ละกรณีขัดแย้งกับ ¬p หรือ ¬q" }
          ]
        }
      ]
    },

    // ═════════════════════════════ บทที่ 8 ═════════════════════════════
    graph: {
      subtitle: "SimpleGraph จุดยอด เส้นเชื่อม ดีกรี และการเดินถึงกัน",
      vocab: [
        ["{V : Type*} [Fintype V]", "ชนิดของจุดยอด และบอกว่ามีจำนวนจำกัด", "<code>[DecidableEq V]</code> = เทียบจุดยอดได้"],
        ["(G : SimpleGraph V)", "กราฟเชิงเดียวบนจุดยอด V", "<code>[DecidableRel G.Adj]</code> จำเป็นเมื่อจะนับดีกรี"],
        ["G.Adj u v", "u กับ v ประชิดกัน (มีเส้นเชื่อม)", "<code>h.symm</code> กลับข้าง"],
        ["G.degree v", "ดีกรีของ v", "<code>decide</code> นับได้ในกราฟเล็ก"],
        ["G.edgeFinset.card", "จำนวนเส้นเชื่อม |E|", "Infoview แสดงเป็น <code>#G.edgeFinset</code>"],
        ["Fintype.card V", "จำนวนจุดยอด |V|", ""],
        ["∑ v, G.degree v", "ผลบวกดีกรีทุกจุดยอด", R`<code>\sum</code>`],
        ["(⊤ : SimpleGraph (Fin n))", "กราฟบริบูรณ์ Kₙ", R`<code>\top</code>`],
        ["G.Reachable u v   G.Connected", "เดินจาก u ถึง v ได้ / กราฟเชื่อมโยง", "<code>h.reachable</code> แปลงเส้นเชื่อมเป็นการเดินถึง"],
        ["P4   C4", "กราฟตัวอย่างที่นิยามไว้ในโค้ด", "เปิดนิยามด้วย <code>simp [P4]</code>"]
      ],
      items: [
        {
          title: "ใช้ทฤษฎีบทการจับมือ",
          statement: R`กราฟ 6 จุดยอดที่ทุกจุดมีดีกรี 4 มีเส้นเชื่อม 12 เส้น`,
          covers: "SimpleGraph, ∀ v, have := ทฤษฎีบท, simp only … at h, omega",
          paper: [R`$\sum_v \deg(v) = 2|E|$`, R`$$\begin{aligned}\sum_v \deg(v) &= 6 \times 4 \\ &= 24\end{aligned}$$`, R`$|E| = 12$ ∎`],
          header: R`theorem tut_handshake {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 6) (hd : ∀ v, G.degree v = 4) : G.edgeFinset.card = 12 := by`,
          setup: "ตัวแปรคือกราฟ <code>G</code> ใด ๆ บนจุดยอด <code>V</code> สมมติฐาน <code>hV</code> (6 จุดยอด) และ <code>hd</code> (ทุกจุดดีกรี 4)",
          steps: [
            { code: "have h := G.sum_degrees_eq_twice_card_edges", explain: "ทฤษฎีบทการจับมือ ∑ deg(v) = 2|E| เป็นสมมติฐาน <code>h</code>" },
            { code: "simp only [hd] at h", explain: "แทนดีกรีทุกจุดด้วย 4" },
            { code: "simp only [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at h", explain: "ผลบวกของค่าคงที่ 4 บน 6 จุด = 6 · 4" },
            { code: "omega", explain: "“24 = 2|E| ดังนั้น |E| = 12”" }
          ]
        },
        {
          title: "ตรวจกราฟที่กำหนดให้",
          statement: R`ใน $P_4$ (0 — 1 — 2 — 3) จุด 1 กับ 2 ประชิดกัน และจุด 0 มีดีกรี 1`,
          covers: "G.Adj, G.degree, simp [นิยาม], decide",
          prelude: ["graphs"],
          paper: [R`$\{1, 2\}$ เป็นเส้นเชื่อมของ $P_4$`, R`จุด 0 ประชิดกับ 1 เท่านั้น จึง $\deg(0) = 1$ ∎`],
          header: R`theorem tut_p4 : P4.Adj 1 2 ∧ P4.degree 0 = 1 := by`,
          setup: "<code>P4</code> นิยามไว้ส่วนบนของไฟล์ — ไม่มีตัวแปร เป็นการตรวจกราฟเฉพาะ",
          steps: [
            { code: "constructor", explain: "แยกสองข้อ" },
            { code: "· simp [P4]", explain: "เปิดนิยาม P4 แล้วตรวจว่า 2 = 1 + 1" },
            { code: "· decide", explain: "นับเพื่อนบ้านของ 0 ทุกจุด (กราฟเล็ก decide ตรวจได้)" }
          ]
        },
        {
          title: "การเดินถึงกัน",
          statement: R`ใน $P_4$ จุด 2 เดินถึงได้จากจุด 0`,
          covers: "have … := by, Reachable, h.reachable, .trans",
          prelude: ["graphs"],
          paper: [R`$0 \sim 1$ และ $1 \sim 2$`, R`ต่อกันได้แนวเดิน $0 \to 1 \to 2$ ∎`],
          header: R`theorem tut_reach : P4.Reachable 0 2 := by`,
          setup: "<code>Reachable u v</code> = มีแนวเดิน (walk) จาก u ถึง v",
          steps: [
            { code: "have h01 : P4.Adj 0 1 := by simp [P4]", explain: "“0 ประชิด 1”" },
            { code: "have h12 : P4.Adj 1 2 := by simp [P4]", explain: "“1 ประชิด 2”" },
            { code: "exact h01.reachable.trans h12.reachable", explain: "เส้นเชื่อมแต่ละเส้นให้การเดินถึง แล้ว <code>.trans</code> ต่อสองช่วงเข้าด้วยกัน" }
          ]
        }
      ]
    }
  };

  const goals = window.TUTORIAL_GOALS || {};
  for (const [id, tut] of Object.entries(T)) {
    const C = window.CHAPTER_DATA && window.CHAPTER_DATA[id];
    if (!C) continue;
    tut.items.forEach((t, i) => {
      const g = (goals[id] || [])[i] || [];
      t.start = g[0] || "(ดูใน Infoview)";
      t.steps.forEach((st, k) => { st.goal = g[k + 1] || "(ดูใน Infoview)"; });
    });
    C.tutorial = tut;
  }
})();
