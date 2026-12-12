// ข้อมูลแบบฝึกหัดบท "Set, Relation, Function" (เขียนบทพิสูจน์ด้วย Lean 4)
// โครงสร้างข้อมูลเหมือนบทที่ 3 (ดูคำอธิบายฟิลด์ใน proofs-data.js)
(function () {
  const R = String.raw;

  const preludes = {
    relprops: R`-- นิยามสมบัติของความสัมพันธ์ตามสไลด์ (ไม่ต้องแก้ส่วนนี้)
/-- Reflexive: ทุก x สัมพันธ์กับตัวเอง -/
def IsReflexive {α : Type*} (R : α → α → Prop) : Prop := ∀ x, R x x
/-- Symmetric: x R y → y R x -/
def IsSymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x
/-- Transitive: x R y ∧ y R z → x R z -/
def IsTransitive {α : Type*} (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z
/-- Antisymmetric: x R y ∧ y R x → x = y -/
def IsAntisymmetric {α : Type*} (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y`,
    modthree: R`-- นิยามสำหรับตัวอย่าง (ไม่ต้องแก้ส่วนนี้)
/-- a ~ b เมื่อ a และ b หารด้วย 3 แล้วเหลือเศษเท่ากัน -/
def ModThree (a b : ℤ) : Prop := a % 3 = b % 3`,
    linear: R`-- นิยามฟังก์ชัน (ไม่ต้องแก้ส่วนนี้)
/-- f(x) = 3x − 2 -/
noncomputable def lin (x : ℝ) : ℝ := 3 * x - 2
/-- g(y) = (y + 2) / 3 -/
noncomputable def linInv (y : ℝ) : ℝ := (y + 2) / 3`
  };

  const sections = [
    // ───────────────────────────── SET ─────────────────────────────
    {
      id: "set",
      name: "Set",
      th: "เซต",
      idea: "เซตเท่ากันเมื่อมีสมาชิกเหมือนกันทุกตัว ดังนั้นการพิสูจน์ว่าเซตสองเซตเท่ากันคือการหยิบสมาชิก x มาหนึ่งตัว แล้วแสดงว่า x อยู่ในเซตทางซ้ายก็ต่อเมื่อ x อยู่ในเซตทางขวา ซึ่งจะกลายเป็นข้อความทางตรรกศาสตร์ (∧, ∨, ¬) ของ x ∈ A, x ∈ B",
      form: R`$$A = B \iff (A \subseteq B) \land (B \subseteq A) \iff \forall x,\; (x \in A \leftrightarrow x \in B)$$
$$x \in A \cup B \iff x \in A \lor x \in B, \quad x \in A \cap B \iff x \in A \land x \in B, \quad x \in A^c \iff \neg (x \in A)$$`,
      warn: R`ใน Lean ผลต่างของเซตเขียน <code>A \ B</code> (พิมพ์ <code>\\</code>) และส่วนเติมเต็มเขียน <code>Aᶜ</code> (พิมพ์ <code>\^c</code>) — เซตใน Lean มีชนิดของสมาชิกกำกับเสมอ เช่น <code>Set ℕ</code> ส่วนเซตจำกัดที่นับจำนวนสมาชิกได้ใช้ <code>Finset</code>`,
      leanPattern: "ext x → simp only [Set.mem_union, Set.mem_inter_iff, …] → tauto",
      example: {
        title: "ตัวอย่างจากสไลด์: กฎของ De Morgan",
        statement: R`$(A \cup B)^c = A^c \cap B^c$`,
        paper: [
          R`ให้ $x$ เป็นสมาชิกใด ๆ: $x \in (A \cup B)^c \iff \neg(x \in A \lor x \in B)$`,
          R`$\iff \neg(x \in A) \land \neg(x \in B)$ (De Morgan ของตรรกศาสตร์)`,
          R`$\iff x \in A^c \land x \in B^c \iff x \in A^c \cap B^c$ ∎`
        ],
        lean: R`theorem set_compl_union {α : Type*} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  -- เซตเท่ากัน: พิจารณาสมาชิก x ใด ๆ
  ext x
  -- แปลงการเป็นสมาชิกเป็นข้อความตรรกศาสตร์
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  -- เหลือ ¬(x ∈ A ∨ x ∈ B) ↔ ¬x ∈ A ∧ ¬x ∈ B ซึ่งเป็นสัจนิรันดร์
  tauto`
      },
      exercises: [
        {
          id: "st-s1", source: "slide",
          title: "De Morgan อีกรูปหนึ่ง",
          statement: R`$(A \cap B)^c = A^c \cup B^c$`,
          lean: R`theorem set_compl_inter {α : Type*} (A B : Set α) : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  sorry`,
          solution: R`  ext x
  simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]
  tauto`,
          paper: [
            R`$x \in (A \cap B)^c \iff \neg(x \in A \land x \in B) \iff \neg(x \in A) \lor \neg(x \in B)$`,
            R`$\iff x \in A^c \cup B^c$ ∎`
          ],
          hints: ["เปลี่ยนการเป็นสมาชิกเป็นข้อความ ∧ / ∨ / ¬", "ใช้ De Morgan ของตรรกศาสตร์: ¬(P ∧ Q) ≡ ¬P ∨ ¬Q"],
          leanHints: ["รูปแบบเดียวกับตัวอย่าง: ext x แล้ว simp only […] แล้ว tauto", "ชื่อทฤษฎีบท: Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union"]
        },
        {
          id: "st-s2", source: "slide",
          title: "กฎการแจกแจง",
          statement: R`$A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$`,
          lean: R`theorem set_inter_union_distrib {α : Type*} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  sorry`,
          solution: R`  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto`,
          paper: [
            R`$x \in A \cap (B \cup C) \iff x \in A \land (x \in B \lor x \in C)$`,
            R`$\iff (x \in A \land x \in B) \lor (x \in A \land x \in C)$ (การแจกแจงของ ∧ บน ∨)`,
            R`$\iff x \in (A \cap B) \cup (A \cap C)$ ∎`
          ],
          hints: ["เขียนการเป็นสมาชิกของทั้งสองข้างเป็นข้อความตรรกศาสตร์", "P ∧ (Q ∨ R) ≡ (P ∧ Q) ∨ (P ∧ R)"],
          leanHints: ["ext x แล้ว simp only [Set.mem_inter_iff, Set.mem_union] แล้ว tauto"]
        },
        {
          id: "st-s3", source: "slide",
          title: "ผลต่างสมมาตร",
          statement: R`$(A - B) \cup (B - A) = (A \cup B) - (A \cap B)$ (ทั้งสองแบบคือนิยามของ $A \triangle B$)`,
          lean: R`theorem set_symmDiff_eq {α : Type*} (A B : Set α) :
    (A \ B) ∪ (B \ A) = (A ∪ B) \ (A ∩ B) := by
  sorry`,
          solution: R`  ext x
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
  tauto`,
          paper: [
            R`ซ้าย: $(x \in A \land x \notin B) \lor (x \in B \land x \notin A)$`,
            R`ขวา: $(x \in A \lor x \in B) \land \neg(x \in A \land x \in B)$`,
            R`ทั้งสองข้างหมายถึง “$x$ อยู่ในเซตใดเซตหนึ่งพอดี” (XOR) ตรวจด้วยตารางค่าความจริง 4 กรณีได้ ∎`
          ],
          hints: ["x ∈ A − B ⟺ x ∈ A ∧ ¬(x ∈ B)", "ลองทำตารางค่าความจริงของ x ∈ A และ x ∈ B ทั้ง 4 กรณี"],
          leanHints: ["Set.mem_sdiff : x ∈ A \\ B ↔ x ∈ A ∧ x ∉ B", "ext x แล้ว simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] แล้ว tauto"]
        },
        {
          id: "st-s4", source: "slide",
          title: "สมบัติของผลต่างสมมาตร",
          statement: R`$A \triangle A = \varnothing$ และ $A \triangle \varnothing = A$`,
          lean: R`theorem set_symmDiff_props {α : Type*} (A : Set α) :
    symmDiff A A = ∅ ∧ symmDiff A ∅ = A := by
  sorry`,
          solution: R`  constructor
  · ext x
    simp [symmDiff]
  · ext x
    simp [symmDiff]`,
          paper: [
            R`$$\begin{aligned}A \triangle A &= (A - A) \cup (A - A) \\ &= \varnothing \cup \varnothing \\ &= \varnothing\end{aligned}$$`,
            R`$$\begin{aligned}A \triangle \varnothing &= (A - \varnothing) \cup (\varnothing - A) \\ &= A \cup \varnothing \\ &= A\end{aligned}$$ ∎`
          ],
          hints: ["ใช้นิยาม A △ B = (A − B) ∪ (B − A)", "A − A = ∅ และ A − ∅ = A"],
          leanHints: [
            "เป้าหมายเป็น ∧ ใช้ constructor แยกเป็นสองเป้าหมาย",
            "แต่ละเป้าหมาย: ext x แล้ว simp [symmDiff] (ให้ simp เปิดนิยาม symmDiff)"
          ]
        },
        {
          id: "st-s5", source: "extra",
          title: "ยูเนียนกับเซตที่ใหญ่กว่า",
          statement: R`ถ้า $A \subseteq B$ แล้ว $A \cup B = B$`,
          lean: R`theorem set_union_of_subset {α : Type*} (A B : Set α) (h : A ⊆ B) :
    A ∪ B = B := by
  sorry`,
          solution: R`  ext x
  constructor
  · rintro (hx | hx)
    · exact h hx
    · exact hx
  · intro hx
    exact Or.inr hx`,
          paper: [
            R`($\subseteq$) ถ้า $x \in A \cup B$: กรณี $x \in A$ จะได้ $x \in B$ เพราะ $A \subseteq B$ กรณี $x \in B$ ชัดเจน`,
            R`($\supseteq$) ถ้า $x \in B$ แล้ว $x \in A \cup B$ ∎`
          ],
          hints: ["พิสูจน์สองทิศทาง ⊆ และ ⊇", "A ⊆ B แปลว่า ทุก x ∈ A ทำให้ x ∈ B"],
          leanHints: [
            "หลัง ext x ใช้ constructor แยกสองทิศทางของ ↔",
            "ทิศแรก rintro (hx | hx) แยกกรณีของ ∨ — h hx : x ∈ B",
            "ทิศที่สอง exact Or.inr hx (อยู่ฝั่งขวาของ ∨)"
          ]
        },
        {
          id: "st-s6", source: "slide",
          title: "จำนวนสมาชิกของเพาเวอร์เซต",
          statement: R`$|P(\{1,2,3\})| = 8$ และ $|P(P(P(P(\varnothing))))| = 16$`,
          lean: R`theorem set_powerset_card :
    (Finset.powerset ({1, 2, 3} : Finset ℕ)).card = 8 ∧
    (Finset.powerset (Finset.powerset (Finset.powerset
      (Finset.powerset (∅ : Finset ℕ))))).card = 16 := by
  sorry`,
          solution: R`  constructor
  · decide
  · simp [Finset.card_powerset]`,
          paper: [
            R`ทฤษฎีบท: ถ้า $|S| = n$ แล้ว $|P(S)| = 2^n$ (สมาชิกแต่ละตัวเลือก “เอา/ไม่เอา” ได้ 2 ทาง)`,
            R`$$\begin{aligned}|P(\{1,2,3\})| &= 2^3 \\ &= 8\end{aligned}$$`,
            R`$|\varnothing| = 0 \to |P(\varnothing)| = 2^0 = 1 \to 2^1 = 2 \to 2^2 = 4 \to 2^4 = 16$ ∎`
          ],
          hints: ["|P(S)| = 2^|S|", "ไล่จากในออกนอก: |∅| = 0"],
          leanHints: [
            "ส่วนแรกเป็นการคำนวณบนเซตจำกัด ใช้ decide",
            "ส่วนที่สองใช้ simp [Finset.card_powerset] (Finset.card_powerset : s.powerset.card = 2 ^ s.card)"
          ]
        },
        {
          id: "st-s7", source: "slide",
          title: "จำนวนสมาชิกของอินเตอร์เซกชัน",
          statement: R`ถ้า $|A| = 5$, $|B| = 8$ และ $|A \cup B| = 11$ จงแสดงว่า $|A \cap B| = 2$`,
          lean: R`theorem set_card_inter (A B : Finset ℕ) (hA : A.card = 5) (hB : B.card = 8)
    (hU : (A ∪ B).card = 11) : (A ∩ B).card = 2 := by
  sorry`,
          solution: R`  have h := Finset.card_union_add_card_inter A B
  omega`,
          paper: [
            R`$|A \cup B| = |A| + |B| - |A \cap B|$ (สมาชิกใน $A \cap B$ ถูกนับซ้ำ)`,
            R`$11 = 5 + 8 - |A \cap B|$ ดังนั้น $|A \cap B| = 2$ ∎`
          ],
          hints: ["สมาชิกที่อยู่ทั้ง A และ B ถูกนับสองครั้งใน |A| + |B|"],
          leanHints: [
            "Finset.card_union_add_card_inter A B : (A ∪ B).card + (A ∩ B).card = A.card + B.card",
            "have h := … แล้วปิดด้วย omega"
          ]
        },
        {
          id: "st-s8", source: "extra",
          title: "ลดรูปนิพจน์เซต",
          statement: R`$A \cap (A \cap B^c)^c = A \cap B$`,
          lean: R`theorem set_simplify {α : Type*} (A B : Set α) : A ∩ (A ∩ Bᶜ)ᶜ = A ∩ B := by
  sorry`,
          solution: R`  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff]
  tauto`,
          paper: [
            R`$(A \cap B^c)^c = A^c \cup B$ (De Morgan และ $(B^c)^c = B$)`,
            R`$$\begin{aligned}A \cap (A^c \cup B) &= (A \cap A^c) \cup (A \cap B) \\ &= \varnothing \cup (A \cap B) \\ &= A \cap B\end{aligned}$$ ∎`
          ],
          hints: ["ใช้ De Morgan กับ (A ∩ Bᶜ)ᶜ ก่อน", "ตามด้วยกฎการแจกแจง และ A ∩ Aᶜ = ∅"],
          leanHints: ["ext x แล้ว simp only [Set.mem_inter_iff, Set.mem_compl_iff] แล้ว tauto"]
        }
      ]
    },

    // ───────────────────────────── RELATION ─────────────────────────────
    {
      id: "relation",
      name: "Relation",
      th: "ความสัมพันธ์",
      idea: "ความสัมพันธ์บนเซต S คือเซตย่อยของ S × S ใน Lean เขียนเป็นฟังก์ชัน R : S → S → Prop โดย R x y หมายถึง (x, y) ∈ R สมบัติแต่ละแบบเป็นข้อความ ∀ จึงพิสูจน์ด้วยการหยิบสมาชิกมาแล้วแสดงตามนิยาม และหักล้างด้วยตัวอย่างค้าน",
      form: R`$$\text{Reflexive: } \forall x,\, xRx \qquad \text{Symmetric: } xRy \to yRx \qquad \text{Transitive: } xRy \land yRz \to xRz$$
$$\text{Antisymmetric: } xRy \land yRx \to x = y$$
$$\text{Equivalence} = \text{Ref} + \text{Sym} + \text{Trans}, \qquad \text{Partial Order} = \text{Ref} + \text{Antisym} + \text{Trans}$$`,
      leanPattern: "intro x y h → แตกนิยาม (obtain) → พิสูจน์ R y x — ข้อความ ¬ ใช้ intro h แล้วหาตัวอย่างค้าน",
      example: {
        title: "ตัวอย่าง: ความสัมพันธ์ “เศษจากการหารด้วย 3 เท่ากัน” เป็น equivalence relation",
        statement: R`ให้ $a \sim b$ เมื่อ $a \bmod 3 = b \bmod 3$ จงพิสูจน์ว่า $\sim$ เป็นความสัมพันธ์สมมูล`,
        paper: [
          R`Reflexive: $a \bmod 3 = a \bmod 3$`,
          R`Symmetric: ถ้า $a \bmod 3 = b \bmod 3$ แล้ว $b \bmod 3 = a \bmod 3$`,
          R`Transitive: ถ้า $a \bmod 3 = b \bmod 3$ และ $b \bmod 3 = c \bmod 3$ แล้ว $a \bmod 3 = c \bmod 3$ ∎`
        ],
        prelude: ["modthree"],
        lean: R`theorem modThree_equivalence : Equivalence ModThree := by
  -- Equivalence ต้องการ 3 ส่วน: refl, symm, trans
  constructor
  · intro x
    rfl                          -- x % 3 = x % 3
  · intro x y h
    unfold ModThree at h ⊢       -- h : x % 3 = y % 3
    exact h.symm
  · intro x y z h1 h2
    unfold ModThree at h1 h2 ⊢
    rw [h1, h2]`
      },
      exercises: [
        {
          id: "st-r1", source: "slide",
          title: "การหารลงตัวบน ℕ: สะท้อนและถ่ายทอด",
          statement: R`ความสัมพันธ์ $a \mid b$ บนจำนวนนับเป็น reflexive และ transitive`,
          prelude: ["relprops"],
          lean: R`theorem rel_dvd_refl_trans :
    IsReflexive (fun a b : ℕ => a ∣ b) ∧ IsTransitive (fun a b : ℕ => a ∣ b) := by
  sorry`,
          solution: R`  constructor
  · intro a
    exact dvd_refl a
  · intro a b c h1 h2
    exact dvd_trans h1 h2`,
          paper: [
            R`Reflexive: $a = a \cdot 1$ ดังนั้น $a \mid a$`,
            R`Transitive: $b = ak$, $c = bl$ ได้ $c = a(kl)$ ดังนั้น $a \mid c$ ∎`
          ],
          hints: ["ใช้นิยามการหารลงตัว", "ข้อ transitive คือแบบฝึกอุ่นเครื่องในบทที่ 3"],
          leanHints: [
            "IsReflexive R คือ ∀ x, R x x และ IsTransitive R คือ ∀ x y z, R x y → R y z → R x z (ดูนิยามในโค้ดทั้งไฟล์)",
            "ใช้ทฤษฎีบท dvd_refl a และ dvd_trans h1 h2"
          ]
        },
        {
          id: "st-r2", source: "slide",
          title: "≤ บน ℤ เป็น antisymmetric",
          statement: R`ถ้า $a \le b$ และ $b \le a$ แล้ว $a = b$`,
          prelude: ["relprops"],
          lean: R`theorem rel_le_antisymm : IsAntisymmetric (fun a b : ℤ => a ≤ b) := by
  sorry`,
          solution: R`  intro a b h1 h2
  exact le_antisymm h1 h2`,
          paper: [R`ถ้า $a \ne b$ จะได้ $a < b$ และ $b < a$ พร้อมกัน ซึ่งเป็นไปไม่ได้ ดังนั้น $a = b$ ∎`],
          hints: ["นึกถึงเส้นจำนวน: a อยู่ไม่ขวาของ b และ b อยู่ไม่ขวาของ a"],
          leanHints: ["IsAntisymmetric R คือ ∀ x y, R x y → R y x → x = y", "intro a b h1 h2 แล้ว exact le_antisymm h1 h2 (หรือ omega)"]
        },
        {
          id: "st-r3", source: "slide",
          title: "∣ บน ℤ ไม่เป็น antisymmetric",
          statement: R`การหารลงตัวบนจำนวนเต็ม (รวมจำนวนลบ) ไม่เป็น antisymmetric <span class="muted">(แต่บน ℤ⁺ เป็น)</span>`,
          prelude: ["relprops"],
          lean: R`theorem rel_dvd_not_antisymm : ¬ IsAntisymmetric (fun a b : ℤ => a ∣ b) := by
  sorry`,
          solution: R`  intro h
  have h1 : (1 : ℤ) ∣ -1 := by norm_num
  have h2 : (-1 : ℤ) ∣ 1 := by norm_num
  have h3 := h 1 (-1) h1 h2
  norm_num at h3`,
          paper: [
            R`ตัวอย่างค้าน: $1 \mid -1$ และ $-1 \mid 1$ แต่ $1 \neq -1$`,
            R`ดังนั้นข้อความ “$a \mid b \land b \mid a \to a = b$” ไม่จริงทุกกรณี ∎`
          ],
          hints: ["หักล้างข้อความ ∀ ด้วยตัวอย่างค้านหนึ่งตัว", "ลองใช้จำนวนลบ"],
          leanHints: [
            "intro h (สมมติว่าเป็น antisymmetric) แล้วหาข้อขัดแย้ง",
            "สร้าง h1 : (1 : ℤ) ∣ -1 และ h2 : (-1 : ℤ) ∣ 1 ด้วย by norm_num",
            "h 1 (-1) h1 h2 : 1 = -1 แล้วใช้ norm_num at … ปิดข้อขัดแย้ง"
          ]
        },
        {
          id: "st-r4", source: "extra",
          title: "ผลต่างเป็นจำนวนคู่: equivalence relation",
          statement: R`ให้ $a \sim b$ เมื่อ $2 \mid (a - b)$ จงพิสูจน์ว่า $\sim$ เป็นความสัมพันธ์สมมูลบน $\mathbb{Z}$`,
          lean: R`theorem rel_even_diff_equiv : Equivalence (fun a b : ℤ => 2 ∣ a - b) := by
  sorry`,
          solution: R`  constructor
  · intro x
    exact ⟨0, by ring⟩
  · intro x y h
    obtain ⟨k, hk⟩ := h
    exact ⟨-k, by linarith⟩
  · intro x y z h1 h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    exact ⟨k + l, by linarith⟩`,
          paper: [
            R`Reflexive: $$\begin{aligned}a - a &= 0 \\ &= 2 \cdot 0\end{aligned}$$`,
            R`Symmetric: $a - b = 2k \Rightarrow b - a = 2(-k)$`,
            R`Transitive: $a - b = 2k,\; b - c = 2l \Rightarrow a - c = 2(k + l)$ ∎`
          ],
          hints: ["ตรวจทีละสมบัติ: reflexive, symmetric, transitive", "ข้อ transitive: บวกสองสมการเข้าด้วยกัน"],
          leanHints: [
            "constructor แยกเป็น 3 เป้าหมาย (refl, symm, trans)",
            "แตกสมมติฐานด้วย obtain ⟨k, hk⟩ := h",
            "พยานคือ 0, -k และ k + l ปิดด้วย ring หรือ linarith"
          ]
        },
        {
          id: "st-r5", source: "extra",
          title: "ผลบวกเป็นจำนวนคู่: สมมาตร",
          statement: R`ความสัมพันธ์ $a \sim b$ เมื่อ $2 \mid (a + b)$ บน $\mathbb{Z}$ เป็น symmetric`,
          prelude: ["relprops"],
          lean: R`theorem rel_even_sum_symm : IsSymmetric (fun a b : ℤ => 2 ∣ a + b) := by
  sorry`,
          solution: R`  intro a b h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith⟩`,
          paper: [R`$a + b = 2k \Rightarrow b + a = a + b = 2k$ ∎`],
          hints: ["การบวกสลับที่ได้"],
          leanHints: ["IsSymmetric R คือ ∀ x y, R x y → R y x", "intro a b h แล้ว obtain ⟨k, hk⟩ := h แล้ว exact ⟨k, by linarith⟩"]
        },
        {
          id: "st-r6", source: "slide",
          title: "< บน ℕ ไม่เป็น reflexive",
          statement: R`ความสัมพันธ์ $a < b$ ไม่เป็น reflexive <span class="muted">(จึงไม่เป็นทั้ง equivalence และ partial order)</span>`,
          prelude: ["relprops"],
          lean: R`theorem rel_lt_not_refl : ¬ IsReflexive (fun a b : ℕ => a < b) := by
  sorry`,
          solution: R`  intro h
  have h0 : 0 < 0 := h 0
  omega`,
          paper: [R`ตัวอย่างค้าน: $0 < 0$ เป็นเท็จ ดังนั้นไม่ใช่ทุก $a$ ที่ $a < a$ ∎`],
          hints: ["reflexive ต้องจริงกับทุก a — หาตัวที่ไม่จริงหนึ่งตัวพอ"],
          leanHints: ["intro h แล้ว h 0 : 0 < 0", "ปิดด้วย omega (หรือ exact lt_irrefl 0 h0)"]
        }
      ]
    },

    // ───────────────────────────── FUNCTION ─────────────────────────────
    {
      id: "function",
      name: "Function",
      th: "ฟังก์ชัน",
      idea: "ฟังก์ชัน f : A → B ส่งสมาชิกแต่ละตัวของ A ไปยังสมาชิกเพียงตัวเดียวของ B ฟังก์ชันหนึ่งต่อหนึ่ง (injective) แยกสมาชิกต่างกันไปยังค่าต่างกัน ฟังก์ชันทั่วถึง (surjective) มีค่าทุกตัวใน codomain และฟังก์ชันที่เป็นทั้งสองแบบ (bijective) มีฟังก์ชันผกผัน",
      form: R`$$\text{Injective: } f(x_1) = f(x_2) \to x_1 = x_2 \qquad \text{Surjective: } \forall y \in B,\; \exists x \in A,\; f(x) = y$$
$$(g \circ f)(x) = g(f(x)), \qquad \text{Bijective} = \text{Injective} + \text{Surjective}$$`,
      leanPattern: "Injective: intro a b h → have : … := h → omega · Surjective: intro y → exact ⟨x, …⟩",
      example: {
        title: "ตัวอย่างจากสไลด์: f(x) = 2x + 1 เป็นฟังก์ชันหนึ่งต่อหนึ่ง",
        statement: R`$f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = 2x + 1$ เป็น injective`,
        paper: [
          R`สมมติ $f(a) = f(b)$ จะได้ $2a + 1 = 2b + 1$`,
          R`ลบ 1 และหารด้วย 2: $a = b$ ∎`
        ],
        lean: R`theorem inj_two_mul_add_one : Function.Injective (fun x : ℤ => 2 * x + 1) := by
  -- Injective f คือ ∀ a b, f a = f b → a = b
  intro a b h
  -- เขียน h ให้อยู่ในรูปที่อ่านง่าย (แทนค่าในฟังก์ชัน)
  have h' : 2 * a + 1 = 2 * b + 1 := h
  omega`
      },
      exercises: [
        {
          id: "st-f1", source: "slide",
          title: "x² ไม่เป็นฟังก์ชันหนึ่งต่อหนึ่ง",
          statement: R`$f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = x^2$ ไม่เป็น injective`,
          lean: R`theorem not_inj_sq : ¬ Function.Injective (fun x : ℤ => x ^ 2) := by
  sorry`,
          solution: R`  intro h
  have h1 : (-2 : ℤ) = 2 := h (by norm_num)
  norm_num at h1`,
          paper: [R`ตัวอย่างค้าน: $$\begin{aligned}f(-2) &= 4 \\ &= f(2)\end{aligned}$$ แต่ $-2 \neq 2$ ∎`],
          hints: ["หาสองค่าที่ต่างกันแต่ยกกำลังสองได้เท่ากัน"],
          leanHints: [
            "intro h แล้วเรียก h กับหลักฐานว่า f(−2) = f(2)",
            "have h1 : (-2 : ℤ) = 2 := h (by norm_num) — Lean จะเติม a₁ = -2, a₂ = 2 จากชนิดที่ระบุ",
            "ปิดด้วย norm_num at h1"
          ]
        },
        {
          id: "st-f2", source: "extra",
          title: "2x + 1 บน ℤ ไม่เป็นฟังก์ชันทั่วถึง",
          statement: R`$f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = 2x + 1$ ไม่เป็น surjective`,
          lean: R`theorem not_surj_two_mul_add_one : ¬ Function.Surjective (fun x : ℤ => 2 * x + 1) := by
  sorry`,
          solution: R`  intro h
  obtain ⟨x, hx⟩ := h 0
  have hx' : 2 * x + 1 = 0 := hx
  omega`,
          paper: [R`ค่า $0$ ไม่มีตัวที่ส่งไปถึง เพราะ $2x + 1$ เป็นจำนวนคี่เสมอ แต่ $0$ เป็นจำนวนคู่ ∎`],
          hints: ["f(x) เป็นจำนวนคี่หรือคู่เสมอ?", "ลองหาค่าใน codomain ที่ไม่มีใครส่งไปถึง"],
          leanHints: ["intro h แล้ว obtain ⟨x, hx⟩ := h 0", "เขียน hx ใหม่เป็น 2 * x + 1 = 0 แล้วปิดด้วย omega"]
        },
        {
          id: "st-f3", source: "extra",
          title: "x + 3 เป็นฟังก์ชันสมนัยหนึ่งต่อหนึ่ง",
          statement: R`$f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = x + 3$ เป็น bijective`,
          lean: R`theorem bij_add_three : Function.Bijective (fun x : ℤ => x + 3) := by
  sorry`,
          solution: R`  constructor
  · intro a b h
    have h' : a + 3 = b + 3 := h
    omega
  · intro y
    exact ⟨y - 3, by ring⟩`,
          paper: [
            R`Injective: $a + 3 = b + 3 \Rightarrow a = b$`,
            R`Surjective: สำหรับ $y$ ใด ๆ เลือก $x = y - 3$ จะได้ $f(x) = y$ ∎`
          ],
          hints: ["พิสูจน์ทั้ง injective และ surjective", "surjective: แก้สมการ x + 3 = y หา x"],
          leanHints: [
            "Bijective คือ Injective ∧ Surjective ใช้ constructor",
            "ส่วน surjective: intro y แล้ว exact ⟨y - 3, by ring⟩"
          ]
        },
        {
          id: "st-f4", source: "slide",
          title: "ประกอบฟังก์ชันหนึ่งต่อหนึ่ง",
          statement: R`ถ้า $f$ และ $g$ เป็น injective แล้ว $g \circ f$ เป็น injective`,
          lean: R`theorem comp_injective {α β γ : Type*} (f : α → β) (g : β → γ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  sorry`,
          solution: R`  intro a b h
  exact hf (hg h)`,
          paper: [
            R`สมมติ $g(f(a)) = g(f(b))$ เพราะ $g$ เป็น injective จะได้ $f(a) = f(b)$`,
            R`เพราะ $f$ เป็น injective จะได้ $a = b$ ∎`
          ],
          hints: ["ใช้สมบัติ injective ของ g ก่อน แล้วจึงของ f"],
          leanHints: ["intro a b h — h : (g ∘ f) a = (g ∘ f) b", "hg h : f a = f b และ hf (hg h) : a = b"]
        },
        {
          id: "st-f5", source: "extra",
          title: "ประกอบฟังก์ชันทั่วถึง",
          statement: R`ถ้า $f$ และ $g$ เป็น surjective แล้ว $g \circ f$ เป็น surjective`,
          lean: R`theorem comp_surjective {α β γ : Type*} (f : α → β) (g : β → γ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (g ∘ f) := by
  sorry`,
          solution: R`  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, by show g (f x) = z; rw [hx, hy]⟩`,
          paper: [
            R`ให้ $z \in C$ เพราะ $g$ ทั่วถึง มี $y$ ที่ $g(y) = z$`,
            R`เพราะ $f$ ทั่วถึง มี $x$ ที่ $f(x) = y$ ดังนั้น $$\begin{aligned}(g \circ f)(x) &= g(y) \\ &= z\end{aligned}$$ ∎`
          ],
          hints: ["เริ่มจากปลายทาง z แล้วถอยกลับทีละฟังก์ชัน"],
          leanHints: [
            "intro z แล้ว obtain ⟨y, hy⟩ := hg z และ obtain ⟨x, hx⟩ := hf y",
            "พยานคือ x — เขียนเป้าหมายใหม่ด้วย show g (f x) = z แล้ว rw [hx, hy]"
          ]
        },
        {
          id: "st-f6", source: "extra",
          title: "g ∘ f หนึ่งต่อหนึ่ง ⇒ f หนึ่งต่อหนึ่ง",
          statement: R`ถ้า $g \circ f$ เป็น injective แล้ว $f$ เป็น injective`,
          lean: R`theorem injective_of_comp {α β γ : Type*} (f : α → β) (g : β → γ)
    (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  sorry`,
          solution: R`  intro a b hab
  apply h
  show g (f a) = g (f b)
  rw [hab]`,
          paper: [R`สมมติ $f(a) = f(b)$ จะได้ $g(f(a)) = g(f(b))$ เพราะ $g \circ f$ เป็น injective จึงได้ $a = b$ ∎`],
          hints: ["ใส่ g ลงทั้งสองข้างของ f(a) = f(b)"],
          leanHints: ["intro a b hab แล้ว apply h เปลี่ยนเป้าหมายเป็น (g ∘ f) a = (g ∘ f) b", "show g (f a) = g (f b) แล้ว rw [hab]"]
        },
        {
          id: "st-f7", source: "slide",
          title: "ฟังก์ชันผกผัน",
          statement: R`ให้ $f(x) = 3x - 2$ และ $g(y) = \dfrac{y + 2}{3}$ บนจำนวนจริง จงแสดงว่า $g$ เป็นฟังก์ชันผกผันของ $f$: $g(f(x)) = x$ และ $f(g(y)) = y$`,
          prelude: ["linear"],
          lean: R`theorem lin_inverse : Function.LeftInverse linInv lin ∧ Function.RightInverse linInv lin := by
  sorry`,
          solution: R`  constructor
  · intro x
    unfold lin linInv
    ring
  · intro y
    unfold lin linInv
    ring`,
          paper: [
            R`$$\begin{aligned}g(f(x)) &= \dfrac{(3x - 2) + 2}{3} \\ &= \dfrac{3x}{3} \\ &= x\end{aligned}$$`,
            R`$$\begin{aligned}f(g(y)) &= 3 \cdot \dfrac{y + 2}{3} - 2 \\ &= y + 2 - 2 \\ &= y\end{aligned}$$ ∎`
          ],
          hints: ["แทนค่าแล้วจัดรูป", "f เป็น bijective จึงมีฟังก์ชันผกผัน"],
          leanHints: [
            "LeftInverse g f คือ ∀ x, g (f x) = x และ RightInverse g f คือ ∀ y, f (g y) = y",
            "แต่ละส่วน: intro แล้ว unfold lin linInv แล้ว ring"
          ]
        }
      ]
    }
  ];

  const warmup = {
    id: "st-w1", source: "extra",
    title: "อุ่นเครื่อง: การเป็นสมาชิก",
    statement: R`$3 \in \{1, 2, 3\}$`,
    lean: R`theorem set_warm : (3 : ℕ) ∈ ({1, 2, 3} : Set ℕ) := by
  sorry`,
    solution: R`  simp`,
    paper: [R`$3$ เป็นสมาชิกตัวที่สามของเซต ∎`],
    hints: ["ดูว่า 3 อยู่ในรายการสมาชิกหรือไม่"],
    leanHints: ["simp จะแปลง x ∈ {a, b, c} เป็น x = a ∨ x = b ∨ x = c แล้วตรวจให้"]
  };

  const quiz = [
    { q: R`$|P(\{a, b, c, d\})| = \;?$`, options: ["4", "8", "16", "32"], answer: 2,
      why: R`$$\begin{aligned}|P(S)| &= 2^{|S|} \\ &= 2^4 \\ &= 16\end{aligned}$$` },
    { q: R`ถ้า $|A| = 5$, $|B| = 8$, $|A \cup B| = 11$ แล้ว $|A \cap B| = \;?$`, options: ["1", "2", "3", "13"], answer: 1,
      why: R`$$\begin{aligned}|A \cap B| &= |A| + |B| - |A \cup B| \\ &= 13 - 11 \\ &= 2\end{aligned}$$` },
    { q: R`$\le$ บน $\mathbb{Z}$ เป็นความสัมพันธ์แบบใด`, options: ["Equivalence relation", "Partial order", "ไม่เป็นทั้งสองแบบ"], answer: 1,
      why: "สะท้อน (a ≤ a), ปฏิสมมาตร และถ่ายทอด แต่ไม่สมมาตร (1 ≤ 2 แต่ 2 ≰ 1)" },
    { q: R`“$x$ และ $y$ เกิดปีเดียวกัน” บนเซตของคน`, options: ["Equivalence relation", "Partial order", "ไม่เป็นทั้งสองแบบ"], answer: 0,
      why: "สะท้อน สมมาตร และถ่ายทอด — แบ่งคนออกเป็นกลุ่มตามปีเกิด (equivalence class)" },
    { q: R`$a \mid b$ บน $\mathbb{Z}^+$`, options: ["Equivalence relation", "Partial order", "ไม่เป็นทั้งสองแบบ"], answer: 1,
      why: R`สะท้อน ปฏิสมมาตร (บนจำนวนบวก $a \mid b \land b \mid a \Rightarrow a = b$) และถ่ายทอด` },
    { q: R`$a < b$ บน $\mathbb{Z}$`, options: ["Equivalence relation", "Partial order", "ไม่เป็นทั้งสองแบบ"], answer: 2,
      why: R`ไม่สะท้อน เพราะ $a < a$ เป็นเท็จ` },
    { q: R`$f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = x^2$`, options: ["Injective อย่างเดียว", "Surjective อย่างเดียว", "Bijective", "ไม่เป็นทั้งสองแบบ"], answer: 3,
      why: R`$f(-2) = f(2)$ จึงไม่ injective และไม่มี $x$ ที่ $x^2 = -1$ จึงไม่ surjective` },
    { q: R`$f : \mathbb{Z} \to \mathbb{Z}$, $f(x) = 2x + 1$`, options: ["Injective อย่างเดียว", "Surjective อย่างเดียว", "Bijective", "ไม่เป็นทั้งสองแบบ"], answer: 0,
      why: "หนึ่งต่อหนึ่ง แต่ค่าเป็นจำนวนคี่เสมอ จึงไม่ถึงจำนวนคู่" },
    { q: R`$f : \mathbb{R} \to \mathbb{R}$, $f(x) = x^3$`, options: ["Injective อย่างเดียว", "Surjective อย่างเดียว", "Bijective", "ไม่เป็นทั้งสองแบบ"], answer: 2,
      why: R`เพิ่มขึ้นตลอด (หนึ่งต่อหนึ่ง) และทุก $y$ มี $x = \sqrt[3]{y}$ (ทั่วถึง)` },
    { q: R`ผลต่างสมมาตร $A \triangle B$ ตรงกับตัวดำเนินการตรรกศาสตร์ใด`, options: ["AND", "OR", "XOR", "NOT"], answer: 2,
      why: R`$x \in A \triangle B$ เมื่อ $x$ อยู่ในเซตใดเซตหนึ่ง<b>พอดี</b>` }
  ];

  const defs = [
    { term: "สมาชิก", def: R`$x \in A$ — ใน Lean: <code>x ∈ A</code> (พิมพ์ <code>\in</code>)` },
    { term: "เซตย่อย", def: R`$A \subseteq B \iff \forall x,\, x \in A \to x \in B$ — <code>A ⊆ B</code> (พิมพ์ <code>\sub</code>)` },
    { term: "ยูเนียน / อินเตอร์เซกชัน", def: R`<code>A ∪ B</code> (<code>\cup</code>), <code>A ∩ B</code> (<code>\cap</code>)` },
    { term: "ส่วนเติมเต็ม / ผลต่าง", def: R`$A^c$ = <code>Aᶜ</code>, $A - B$ = <code>A \ B</code>` },
    { term: "ผลต่างสมมาตร", def: R`$A \triangle B = (A - B) \cup (B - A)$ — <code>symmDiff A B</code>` },
    { term: "เพาเวอร์เซต", def: R`$P(S)$ — <code>Finset.powerset S</code>, $|P(S)| = 2^{|S|}$` },
    { term: "ความสัมพันธ์", def: R`<code>R : α → α → Prop</code> และ <code>IsReflexive R</code>, <code>IsSymmetric R</code>, <code>IsTransitive R</code>, <code>IsAntisymmetric R</code> (นิยามในบทนี้), <code>Equivalence R</code> (มีใน Lean)` },
    { term: "ฟังก์ชัน", def: R`<code>Function.Injective f</code>, <code>Function.Surjective f</code>, <code>Function.Bijective f</code>, <code>g ∘ f</code> (<code>\circ</code>)` }
  ];

  const tactics = [
    ["ext x", "พิสูจน์ว่าเซตเท่ากันโดยพิจารณาสมาชิก x ใด ๆ (เป้าหมายกลายเป็น x ∈ A ↔ x ∈ B)", "“ให้ x เป็นสมาชิกใด ๆ”"],
    ["simp only [Set.mem_union, …]", "แปลงการเป็นสมาชิกเป็นข้อความ ∧ / ∨ / ¬", "ใช้นิยามของ ∪, ∩, ᶜ"],
    ["tauto", "ปิดเป้าหมายที่เป็นสัจนิรันดร์ทางตรรกศาสตร์", "ตรวจด้วยตารางค่าความจริง"],
    ["constructor", "แยกเป้าหมาย P ∧ Q หรือ P ↔ Q หรือโครงสร้าง (เช่น Equivalence) เป็นหลายเป้าหมาย", "พิสูจน์ทีละส่วน"],
    ["rintro (h | h)", "รับสมมติฐาน A ∨ B แล้วแยกกรณีทันที", "แยกกรณี"],
    ["exact Or.inl h / Or.inr h", "พิสูจน์ A ∨ B จากฝั่งซ้าย / ฝั่งขวา", "“จึงได้ … หรือ …”"],
    ["intro a b h", "รับตัวแปรและสมมติฐานของข้อความ ∀ … → …", "“ให้ a, b ที่ …”"],
    ["have h' : 2 * a + 1 = 2 * b + 1 := h", "เขียนสมมติฐานใหม่ในรูปที่แทนค่าฟังก์ชันแล้ว", "แทนค่า f(a)"],
    ["show g (f x) = z", "เขียนเป้าหมายใหม่ในรูปที่เท่ากันตามนิยาม เช่นเปิด ∘", "ใช้นิยามการประกอบ"],
    ["unfold lin", "เปิดนิยามของฟังก์ชันที่ประกาศไว้", "แทนนิยาม"],
    ["decide", "ให้ Lean คำนวณบนเซตจำกัด", "นับ / ตรวจทุกกรณี"]
  ];

  const symbols = [
    ["\\in", "∈"], ["\\notin", "∉"], ["\\sub", "⊆"], ["\\cup", "∪"], ["\\cap", "∩"], ["\\^c", "ᶜ"],
    ["\\\\", "\\"], ["\\empty", "∅"], ["\\circ", "∘"], ["\\and", "∧"], ["\\or", "∨"], ["\\neg", "¬"],
    ["\\iff", "↔"], ["\\to", "→"], ["\\<", "⟨"], ["\\>", "⟩"], ["\\Z", "ℤ"], ["\\N", "ℕ"], ["\\R", "ℝ"]
  ];

  window.CHAPTER_DATA.set = {
    id: "set", no: 2, title: "Set, Relation, Function",
    sections, quiz, defs, tactics, warmup, preludes,
    preludeNames: { relprops: "IsReflexive, IsSymmetric, IsTransitive, IsAntisymmetric", modthree: "ModThree", linear: "lin, linInv" },
    quizTitle: "จำแนกความสัมพันธ์และฟังก์ชัน",
    quizSubtitle: "ทบทวนจำนวนสมาชิก สมบัติของความสัมพันธ์ และชนิดของฟังก์ชัน",
    intro: {
      title: "Lean สำหรับเซต ความสัมพันธ์ และฟังก์ชัน",
      subtitle: "เซตเท่ากันเมื่อสมาชิกเหมือนกัน — ทุกข้อลดเหลือตรรกศาสตร์ของสมาชิก",
      lead: R`ถ้ายังไม่เคยใช้ Lean ให้เริ่มที่หน้า <a href="proofs.html#lean">เริ่มต้นกับ Lean ของบทที่ 3</a> ก่อน`,
      symbols,
      tacticsTitle: "คำสั่ง (tactic) ที่ใช้บ่อยในบทนี้",
      after: R`<p><b>Set กับ Finset:</b> <code>Set α</code> คือเซตทั่วไป (อาจมีสมาชิกไม่จำกัด) ใช้พิสูจน์สมบัติของตัวดำเนินการ ส่วน <code>Finset α</code> คือเซตจำกัดที่หาจำนวนสมาชิก <code>.card</code> ได้</p>`
    }
  };
})();
