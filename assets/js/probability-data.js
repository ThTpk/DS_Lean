// ข้อมูลแบบฝึกหัดบท "Probability" (เขียนบทพิสูจน์ด้วย Lean 4)
// โครงสร้างข้อมูลเหมือนบทที่ 3 (ดูคำอธิบายฟิลด์ใน proofs-data.js)
(function () {
  const R = String.raw;

  const preludes = {
    prob: R`-- นิยามความน่าจะเป็นแบบผลลัพธ์มีโอกาสเท่ากัน (ไม่ต้องแก้ส่วนนี้)
/-- P(A) = |A| / |S| เมื่อทุกผลลัพธ์ในปริภูมิตัวอย่าง S มีโอกาสเท่ากัน -/
def prob {Ω : Type*} (S : Finset Ω) (A : Ω → Prop) [DecidablePred A] : ℚ :=
  ((S.filter A).card : ℚ) / S.card

/-- P(A | B) = P(A ∩ B) / P(B) -/
def condProb {Ω : Type*} (S : Finset Ω) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] : ℚ :=
  prob S (fun x => A x ∧ B x) / prob S B

/-- ถ้านับได้ว่า |A| = nA และ |S| = N แล้ว P(A) = nA / N -/
theorem prob_eq {Ω : Type*} (S : Finset Ω) (A : Ω → Prop) [DecidablePred A] (nA N : ℕ)
    (hA : (S.filter A).card = nA) (hN : S.card = N) : prob S A = nA / N := by
  unfold prob
  rw [hA, hN]

/-- ทอดลูกเต๋าสองลูก: คู่ (ลูกแรก, ลูกที่สอง) -/
def twoDice : Finset (ℕ × ℕ) := Finset.Icc 1 6 ×ˢ Finset.Icc 1 6
/-- สำรับไพ่: (ดอก 0–3, แต้ม 0–12) โดยดอก 0 = โพแดง และแต้ม 10, 11, 12 = J, Q, K -/
def cardDeck : Finset (ℕ × ℕ) := Finset.range 4 ×ˢ Finset.range 13
/-- ผลลัพธ์ 3 ครั้งที่แต่ละครั้งมี 2 แบบ (เหรียญ 3 เหรียญ หรือเพศของลูก 3 คน) -/
def threeBits : Finset (Fin 3 → Bool) := Finset.univ`
  };

  const P = ["prob"];

  const sections = [
    // ───────────────────────────── BASIC ─────────────────────────────
    {
      id: "basic",
      name: "Basic Probability",
      th: "ความน่าจะเป็นเบื้องต้น",
      idea: "การทดลองให้ผลลัพธ์ (simple event) ที่รวมกันเป็นปริภูมิตัวอย่าง S เหตุการณ์ A คือเซตย่อยของ S ถ้าทุกผลลัพธ์มีโอกาสเท่ากัน P(A) คือจำนวนผลลัพธ์ใน A หารด้วยจำนวนผลลัพธ์ทั้งหมด ซึ่งต้องใช้หลักการนับจากบทที่ 5",
      form: R`$$P(A) = \frac{n_A}{N} = \frac{|A|}{|S|}, \qquad 0 \le P(A) \le 1, \qquad P(S) = 1$$`,
      leanPattern: "rw [prob_eq _ _ nA N (by decide) (by decide)] → norm_num",
      warn: R`ใน Lean ความน่าจะเป็นเป็นจำนวนตรรกยะ <code>ℚ</code> ซึ่ง <code>decide</code> คำนวณตรง ๆ ไม่ได้ จึงใช้ทฤษฎีบท <code>prob_eq</code> ที่ให้ไว้: ผู้เรียนบอก $n_A$ และ $N$ เอง แล้ว <code>decide</code> นับยืนยัน จากนั้น <code>norm_num</code> ทำเศษส่วนให้อยู่ในรูปอย่างต่ำ`,
      example: {
        title: "ตัวอย่าง: ผลรวมลูกเต๋าสองลูกเท่ากับ 7",
        statement: R`ทอดลูกเต๋าสองลูก ความน่าจะเป็นที่ผลรวมเป็น 7 เท่ากับเท่าไร`,
        paper: [
          R`$$\begin{aligned}N &= 6 \times 6 \\ &= 36\end{aligned}$$ (หลักการคูณ)`,
          R`ผลรวม 7: $(1,6), (2,5), (3,4), (4,3), (5,2), (6,1)$ จึง $n_A = 6$`,
          R`$$\begin{aligned}P &= 6/36 \\ &= 1/6\end{aligned}$$ ∎`
        ],
        prelude: P,
        lean: R`theorem dice_sum_seven : prob twoDice (fun d => d.1 + d.2 = 7) = 1 / 6 := by
  -- นับ: เหตุการณ์มี 6 ผลลัพธ์ จากทั้งหมด 36 (decide ตรวจการนับให้)
  rw [prob_eq _ _ 6 36 (by decide) (by decide)]
  -- เหลือ (6 : ℚ) / 36 = 1 / 6
  norm_num`
      },
      exercises: [
        {
          id: "pb-b1", source: "extra",
          title: "ได้ 6 อย่างน้อยหนึ่งลูก",
          statement: R`ทอดลูกเต๋าสองลูก ความน่าจะเป็นที่มีลูกใดลูกหนึ่งขึ้น 6 อย่างน้อยหนึ่งลูก`,
          prelude: P,
          lean: R`theorem at_least_one_six : prob twoDice (fun d => d.1 = 6 ∨ d.2 = 6) = 11 / 36 := by
  sorry`,
          solution: R`  rw [prob_eq _ _ 11 36 (by decide) (by decide)]
  norm_num`,
          paper: [
            R`นับตรง: ลูกแรกเป็น 6 มี 6 แบบ ลูกที่สองเป็น 6 มี 6 แบบ ซ้ำ $(6,6)$ หนึ่งแบบ: $6 + 6 - 1 = 11$`,
            R`หรือส่วนเติมเต็ม: ไม่มี 6 เลย $5 \times 5 = 25$ แบบ จึงได้ $36 - 25 = 11$`,
            R`$P = 11/36$ ∎`
          ],
          hints: ["ลองนับส่วนเติมเต็ม: ไม่มีลูกใดขึ้น 6"],
          leanHints: ["rw [prob_eq _ _ nA N (by decide) (by decide)] โดยใส่ nA และ N ที่นับได้", "แล้ว norm_num (ถ้า nA/N อยู่ในรูปอย่างต่ำแล้ว อาจปิดด้วย rw ได้เลย)"]
        },
        {
          id: "pb-b2", source: "extra",
          title: "เหรียญ 3 เหรียญ ได้หัวอย่างน้อย 2 เหรียญ",
          statement: R`โยนเหรียญ 3 เหรียญ ความน่าจะเป็นที่ได้หัว (true) อย่างน้อย 2 เหรียญ`,
          prelude: P,
          lean: R`theorem two_heads :
    prob threeBits (fun ω => 2 ≤ (Finset.univ.filter (fun i => ω i = true)).card) = 1 / 2 := by
  sorry`,
          solution: R`  rw [prob_eq _ _ 4 8 (by decide) (by decide)]
  norm_num`,
          paper: [
            R`$$\begin{aligned}N &= 2^3 \\ &= 8\end{aligned}$$`,
            R`หัว 2 เหรียญ: $\binom{3}{2} = 3$ แบบ, หัว 3 เหรียญ: 1 แบบ รวม $n_A = 4$`,
            R`$$\begin{aligned}P &= 4/8 \\ &= 1/2\end{aligned}$$ ∎`
          ],
          hints: ["แยกกรณีหัว 2 เหรียญ และหัว 3 เหรียญ"],
          leanHints: ["ω : Fin 3 → Bool แทนผลของเหรียญแต่ละเหรียญ", "nA = 4, N = 8"]
        },
        {
          id: "pb-b3", source: "extra",
          title: "ผลรวมอย่างน้อย 10",
          statement: R`ทอดลูกเต๋าสองลูก ความน่าจะเป็นที่ผลรวมอย่างน้อย 10`,
          prelude: P,
          lean: R`theorem sum_at_least_ten : prob twoDice (fun d => 10 ≤ d.1 + d.2) = 1 / 6 := by
  sorry`,
          solution: R`  rw [prob_eq _ _ 6 36 (by decide) (by decide)]
  norm_num`,
          paper: [
            R`ผลรวม 10: $(4,6), (5,5), (6,4)$ · 11: $(5,6), (6,5)$ · 12: $(6,6)$`,
            R`$$\begin{aligned}n_A &= 3 + 2 + 1 \\ &= 6\end{aligned}$$ ดังนั้น $$\begin{aligned}P &= 6/36 \\ &= 1/6\end{aligned}$$ ∎`
          ],
          hints: ["แยกนับผลรวม 10, 11, 12"],
          leanHints: ["nA = 6, N = 36"]
        },
        {
          id: "pb-b4", source: "slide",
          title: "ไพ่โป๊กเกอร์: Four of a kind",
          statement: R`แจกไพ่ 5 ใบ ความน่าจะเป็นที่ได้ four of a kind (แต้มเดียวกัน 4 ใบ) เท่ากับ $\dfrac{13 \times 48}{\binom{52}{5}}$ จงแสดงว่าเท่ากับ $\dfrac{1}{4165}$`,
          lean: R`theorem four_of_a_kind : (13 * 48 : ℚ) / (Nat.choose 52 5 : ℚ) = 1 / 4165 := by
  sorry`,
          solution: R`  rw [show Nat.choose 52 5 = 2598960 by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
    rfl]
  norm_num`,
          paper: [
            R`$$\begin{aligned}N &= \binom{52}{5} \\ &= 2{,}598{,}960\end{aligned}$$ มือ`,
            R`เลือกแต้มที่ได้ 4 ใบ: 13 แบบ แล้วเลือกไพ่ใบที่ห้าจาก 48 ใบที่เหลือ: $$\begin{aligned}n_A &= 13 \times 48 \\ &= 624\end{aligned}$$`,
            R`$$\begin{aligned}P &= 624 / 2{,}598{,}960 \\ &= 1/4165 \\ &\approx 0.00024\end{aligned}$$ ∎`
          ],
          hints: ["เลือกแต้มก่อน แล้วเลือกไพ่ใบที่ห้า", "ใบที่ห้าต้องไม่ใช่แต้มเดียวกัน (ซึ่งหมดแล้ว) จึงเหลือ 48 ใบ"],
          leanHints: [
            "ต้องคำนวณ Nat.choose 52 5 ก่อน: rw [show Nat.choose 52 5 = 2598960 by …]",
            "คำนวณ choose ของจำนวนใหญ่ผ่าน factorial: rw [Nat.choose_eq_factorial_div_factorial (by norm_num)] แล้ว rfl",
            "จากนั้น norm_num"
          ]
        },
        {
          id: "pb-b5", source: "slide",
          title: "ไพ่โป๊กเกอร์: One pair",
          statement: R`จำนวนมือที่ได้ one pair (คู่เดียว) คือ $13 \binom{4}{2} \binom{12}{3} 4^3$ จงแสดงว่าเท่ากับ 1,098,240 <span class="muted">(ความน่าจะเป็น ≈ 0.4226)</span>`,
          lean: R`theorem one_pair_count : 13 * Nat.choose 4 2 * Nat.choose 12 3 * 4 ^ 3 = 1098240 := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`เลือกแต้มของคู่: 13 แบบ และเลือก 2 ดอกจาก 4: $\binom{4}{2}$`,
            R`เลือกแต้มอีก 3 แต้มที่ต่างกันจาก 12 แต้มที่เหลือ: $\binom{12}{3}$ แต่ละแต้มเลือกดอกได้ 4 แบบ: $4^3$`,
            R`$13 \times 6 \times 220 \times 64 = 1{,}098{,}240$ และ $$\begin{aligned}P &= 1{,}098{,}240 / 2{,}598{,}960 \\ &\approx 0.4226\end{aligned}$$ ∎`
          ],
          hints: ["เลือกแต้มของคู่ แล้วเลือกดอก", "อีก 3 ใบต้องแต้มต่างกันทั้งหมด และต่างจากคู่"],
          leanHints: ["decide"]
        }
      ]
    },

    // ───────────────────────────── EVENTS ─────────────────────────────
    {
      id: "events",
      name: "Event Relations",
      th: "ความสัมพันธ์ของเหตุการณ์",
      idea: "เหตุการณ์คือเซต จึงรวมกันด้วย ∪ (หรือ) ∩ (และ) และส่วนเติมเต็ม (ไม่) กฎการบวกมาจากหลักการเพิ่มเข้าตัดออก และกฎส่วนเติมเต็มมีประโยชน์เมื่อโจทย์ถาม “อย่างน้อยหนึ่ง” เหตุการณ์ที่เกิดพร้อมกันไม่ได้ (mutually exclusive) มี P(A ∩ B) = 0",
      form: R`$$P(A \cup B) = P(A) + P(B) - P(A \cap B), \qquad P(A^c) = 1 - P(A)$$`,
      leanPattern: "ทฤษฎีบททั่วไป: unfold prob → ใช้ผลการนับจากบทที่ 2, 5 · โจทย์ตัวเลข: prob_eq + norm_num",
      example: {
        title: "ตัวอย่าง: โพแดงหรือไพ่หน้าคน",
        statement: R`จั่วไพ่ 1 ใบจากสำรับ 52 ใบ ความน่าจะเป็นที่ได้โพแดง (heart) หรือไพ่หน้าคน (J, Q, K)`,
        paper: [
          R`$P(H) = 13/52$, $P(F) = 12/52$, $P(H \cap F) = 3/52$`,
          R`$$\begin{aligned}P(H \cup F) &= \dfrac{13 + 12 - 3}{52} \\ &= \dfrac{22}{52} \\ &= \dfrac{11}{26}\end{aligned}$$ ∎`
        ],
        prelude: P,
        lean: R`theorem heart_or_face : prob cardDeck (fun c => c.1 = 0 ∨ 10 ≤ c.2) = 11 / 26 := by
  -- นับได้ 13 + 12 - 3 = 22 ใบ จาก 52 ใบ
  rw [prob_eq _ _ 22 52 (by decide) (by decide)]
  norm_num`
      },
      exercises: [
        {
          id: "pb-e1", source: "slide",
          title: "กฎส่วนเติมเต็ม",
          statement: R`ถ้า $S \neq \varnothing$ แล้ว $P(A^c) = 1 - P(A)$`,
          prelude: P,
          lean: R`theorem prob_compl {Ω : Type*} (S : Finset Ω) (A : Ω → Prop) [DecidablePred A]
    (hS : S.Nonempty) : prob S (fun x => ¬ A x) = 1 - prob S A := by
  sorry`,
          solution: R`  unfold prob
  have h : (S.filter A).card + (S.filter (fun x => ¬ A x)).card = S.card :=
    Finset.card_filter_add_card_filter_not A
  have hpos : (S.card : ℚ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have h' : ((S.filter A).card : ℚ) + ((S.filter (fun x => ¬ A x)).card : ℚ) = S.card := by
    exact_mod_cast h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos]
  linarith`,
          paper: [
            R`ทุกผลลัพธ์อยู่ใน $A$ หรือ $A^c$ อย่างใดอย่างหนึ่งพอดี: $|A| + |A^c| = |S|$`,
            R`หารด้วย $|S|$: $P(A) + P(A^c) = 1$ ∎`
          ],
          hints: ["นับ |A| + |Aᶜ|", "ต้องการ |S| ≠ 0 เพื่อหาร"],
          leanHints: [
            "Finset.card_filter_add_card_filter_not A : (S.filter A).card + (S.filter (¬ A ·)).card = S.card",
            "แปลงสมการเป็น ℚ ด้วย exact_mod_cast",
            "eq_sub_iff_add_eq ย้ายข้าง, ← add_div รวมเศษส่วน, div_eq_one_iff_eq hpos : a / b = 1 ↔ a = b"
          ]
        },
        {
          id: "pb-e2", source: "slide",
          title: "กฎการบวก",
          statement: R`$P(A \cup B) = P(A) + P(B) - P(A \cap B)$`,
          prelude: P,
          lean: R`theorem prob_union {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) (A B : Ω → Prop)
    [DecidablePred A] [DecidablePred B] :
    prob S (fun x => A x ∨ B x) = prob S A + prob S B - prob S (fun x => A x ∧ B x) := by
  sorry`,
          solution: R`  unfold prob
  rw [Finset.filter_or, Finset.filter_and]
  have h := Finset.card_union_add_card_inter (S.filter A) (S.filter B)
  have h' : ((S.filter A ∪ S.filter B).card : ℚ) + ((S.filter A ∩ S.filter B).card : ℚ)
      = (S.filter A).card + (S.filter B).card := by exact_mod_cast h
  rw [← add_div, ← sub_div]
  congr 1
  linarith`,
          paper: [
            R`หลักการเพิ่มเข้าตัดออก: $|A \cup B| = |A| + |B| - |A \cap B|$`,
            R`หารทั้งสองข้างด้วย $|S|$ ∎`
          ],
          hints: ["ใช้หลักการเพิ่มเข้าตัดออกจากบทที่ 5"],
          leanHints: [
            "Finset.filter_or / Finset.filter_and แปลงเหตุการณ์ ∨ / ∧ เป็น ∪ / ∩ ของเซต",
            "Finset.card_union_add_card_inter แล้ว exact_mod_cast เป็น ℚ",
            "rw [← add_div, ← sub_div] รวมเป็นเศษส่วนเดียว แล้ว congr 1 เหลือเทียบตัวเศษ ปิดด้วย linarith"
          ]
        },
        {
          id: "pb-e3", source: "extra",
          title: "ไม่ได้แต้มซ้ำ",
          statement: R`ทอดลูกเต๋าสองลูก ความน่าจะเป็นที่สองลูกขึ้นแต้มต่างกัน`,
          prelude: P,
          lean: R`theorem not_doubles : prob twoDice (fun d => d.1 ≠ d.2) = 5 / 6 := by
  sorry`,
          solution: R`  rw [prob_eq _ _ 30 36 (by decide) (by decide)]
  norm_num`,
          paper: [R`แต้มซ้ำมี 6 แบบ $P(\text{ซ้ำ}) = 1/6$ ใช้กฎส่วนเติมเต็ม: $1 - 1/6 = 5/6$ ∎`],
          hints: ["ส่วนเติมเต็มคือ “แต้มซ้ำ” ซึ่งนับง่ายกว่า"],
          leanHints: ["nA = 36 − 6 = 30"]
        },
        {
          id: "pb-e4", source: "extra",
          title: "เหตุการณ์ที่เกิดพร้อมกันไม่ได้",
          statement: R`ทอดลูกเต๋าสองลูก ความน่าจะเป็นที่ผลรวมเป็น 2 หรือ 12`,
          prelude: P,
          lean: R`theorem sum_two_or_twelve : prob twoDice (fun d => d.1 + d.2 = 2 ∨ d.1 + d.2 = 12) = 1 / 18 := by
  sorry`,
          solution: R`  rw [prob_eq _ _ 2 36 (by decide) (by decide)]
  norm_num`,
          paper: [
            R`ผลรวม 2 กับผลรวม 12 เกิดพร้อมกันไม่ได้ (mutually exclusive): $P(A \cap B) = 0$`,
            R`$$\begin{aligned}P &= 1/36 + 1/36 \\ &= 2/36 \\ &= 1/18\end{aligned}$$ ∎`
          ],
          hints: ["ผลรวม 2 ได้แบบเดียว ผลรวม 12 ก็แบบเดียว"],
          leanHints: ["nA = 2, N = 36"]
        }
      ]
    },

    // ───────────────────────────── CONDITIONAL ─────────────────────────────
    {
      id: "conditional",
      name: "Conditional Probability",
      th: "ความน่าจะเป็นแบบมีเงื่อนไข",
      idea: "P(A | B) คือความน่าจะเป็นของ A เมื่อรู้แล้วว่า B เกิด เท่ากับการเปลี่ยนปริภูมิตัวอย่างเหลือแค่ B เหตุการณ์ A, B อิสระกัน เมื่อการรู้ B ไม่เปลี่ยนโอกาสของ A ซึ่งสมมูลกับ P(A ∩ B) = P(A) P(B) โจทย์เดียวกันมักคิดได้ทั้งแบบนับ และแบบคูณความน่าจะเป็นแบบมีเงื่อนไขต่อกัน",
      form: R`$$P(A \mid B) = \frac{P(A \cap B)}{P(B)} \;\; (P(B) \ne 0), \qquad P(A \cap B) = P(B)\, P(A \mid B), \qquad \text{อิสระ} \iff P(A \cap B) = P(A)\,P(B)$$`,
      leanPattern: "unfold condProb → rw [prob_eq … (ตัวเศษ), prob_eq … (ตัวส่วน)] → norm_num",
      example: {
        title: "ตัวอย่าง: ผลรวม 8 เมื่อรู้ว่าลูกแรกขึ้น 3",
        statement: R`ทอดลูกเต๋าสองลูก ถ้ารู้ว่าลูกแรกขึ้น 3 ความน่าจะเป็นที่ผลรวมเป็น 8 เท่ากับเท่าไร`,
        paper: [
          R`$B$ = ลูกแรกขึ้น 3: 6 ผลลัพธ์ · $A \cap B$ = $\{(3, 5)\}$: 1 ผลลัพธ์`,
          R`$$\begin{aligned}P(A \mid B) &= \dfrac{1/36}{6/36} \\ &= \dfrac{1}{6}\end{aligned}$$ ∎`
        ],
        prelude: P,
        lean: R`theorem sum_eight_given_three :
    condProb twoDice (fun d => d.1 + d.2 = 8) (fun d => d.1 = 3) = 1 / 6 := by
  unfold condProb
  -- P(A ∩ B) = 1/36 และ P(B) = 6/36
  rw [prob_eq _ _ 1 36 (by decide) (by decide), prob_eq _ _ 6 36 (by decide) (by decide)]
  norm_num`
      },
      exercises: [
        {
          id: "pb-c1", source: "extra",
          title: "ทั้งคู่เป็นเลขคู่ เมื่อผลรวมเป็นเลขคู่",
          statement: R`ทอดลูกเต๋าสองลูก ถ้ารู้ว่าผลรวมเป็นเลขคู่ ความน่าจะเป็นที่ทั้งสองลูกเป็นเลขคู่`,
          prelude: P,
          lean: R`theorem both_even_given_sum_even :
    condProb twoDice (fun d => d.1 % 2 = 0 ∧ d.2 % 2 = 0) (fun d => (d.1 + d.2) % 2 = 0) = 1 / 2 := by
  sorry`,
          solution: R`  unfold condProb
  rw [prob_eq _ _ 9 36 (by decide) (by decide), prob_eq _ _ 18 36 (by decide) (by decide)]
  norm_num`,
          paper: [
            R`ผลรวมคู่ ⟺ คู่ทั้งคู่ ($3 \times 3 = 9$) หรือคี่ทั้งคู่ ($9$) จึง $|B| = 18$`,
            R`ทั้งคู่เป็นเลขคู่ทำให้ผลรวมคู่อยู่แล้ว $|A \cap B| = 9$`,
            R`$$\begin{aligned}P(A \mid B) &= 9/18 \\ &= 1/2\end{aligned}$$ ∎`
          ],
          hints: ["ผลรวมเป็นเลขคู่เมื่อใด", "A ⊆ B จึง A ∩ B = A"],
          leanHints: ["รูปแบบเดียวกับตัวอย่าง: ตัวเศษนับ A ∩ B ตัวส่วนนับ B", "|A ∩ B| = 9, |B| = 18"]
        },
        {
          id: "pb-c2", source: "extra",
          title: "เหตุการณ์อิสระ",
          statement: R`ทอดลูกเต๋าสองลูก ให้ $A$ = ลูกแรกเป็นเลขคู่ และ $B$ = ผลรวมเป็น 7 จงแสดงว่า $A$ กับ $B$ เป็นอิสระกัน`,
          prelude: P,
          lean: R`theorem independent_events :
    prob twoDice (fun d => d.1 % 2 = 0 ∧ d.1 + d.2 = 7)
      = prob twoDice (fun d => d.1 % 2 = 0) * prob twoDice (fun d => d.1 + d.2 = 7) := by
  sorry`,
          solution: R`  rw [prob_eq _ _ 3 36 (by decide) (by decide), prob_eq _ _ 18 36 (by decide) (by decide),
    prob_eq _ _ 6 36 (by decide) (by decide)]
  norm_num`,
          paper: [
            R`$$\begin{aligned}P(A) &= 18/36 \\ &= 1/2\end{aligned}$$, $$\begin{aligned}P(B) &= 6/36 \\ &= 1/6\end{aligned}$$`,
            R`$A \cap B = \{(2,5), (4,3), (6,1)\}$: $$\begin{aligned}P(A \cap B) &= 3/36 \\ &= 1/12 \\ &= \tfrac{1}{2} \cdot \tfrac{1}{6}\end{aligned}$$ จึงอิสระกัน ∎`
          ],
          hints: ["คำนวณ P(A), P(B), P(A ∩ B) แล้วตรวจว่า P(A ∩ B) = P(A) P(B)"],
          leanHints: ["ใช้ prob_eq สามครั้ง (|A ∩ B| = 3, |A| = 18, |B| = 6)"]
        },
        {
          id: "pb-c3", source: "slide",
          title: "เสิร์ฟกาแฟและชา",
          statement: R`เสิร์ฟกาแฟ 2 แก้วและชา 3 แก้วแบบสุ่มให้คน 5 คน (2 คนสั่งกาแฟ 3 คนสั่งชา) ความน่าจะเป็นที่ทุกคนได้ตามที่สั่ง = 0.1 จงแสดงทั้งแบบนับและแบบความน่าจะเป็นแบบมีเงื่อนไข`,
          lean: R`theorem coffee_tea :
    ((Nat.factorial 2 * Nat.factorial 3 : ℕ) : ℚ) / Nat.factorial 5 = 1 / 10 ∧
    (2 / 5 : ℚ) * (1 / 4) = 1 / 10 := by
  sorry`,
          solution: R`  constructor
  · norm_num [Nat.factorial]
  · norm_num`,
          paper: [
            R`แบบนับ: แจกแก้วได้ $5!$ แบบ แบบที่ถูกทั้งหมด: สลับกาแฟกันเอง $2!$ และชากันเอง $3!$ ได้ $$\begin{aligned}\dfrac{2!\,3!}{5!} &= \dfrac{12}{120} \\ &= 0.1\end{aligned}$$`,
            R`แบบมีเงื่อนไข: คนสั่งกาแฟคนแรกได้กาแฟ $2/5$ แล้วคนที่สองได้กาแฟ $1/4$`,
            R`(เมื่อกาแฟถูกครบ ชาก็ถูกเองทั้งหมด) $$\begin{aligned}P &= \tfrac{2}{5} \cdot \tfrac{1}{4} \\ &= 0.1\end{aligned}$$ ∎`
          ],
          hints: ["แบบนับ: จำนวนวิธีที่ถูกทั้งหมด / จำนวนวิธีแจกทั้งหมด", "แบบมีเงื่อนไข: P(A₁) · P(A₂ | A₁)"],
          leanHints: ["constructor แยกสองส่วน", "ส่วนแรกต้องให้ norm_num เปิด factorial: norm_num [Nat.factorial]"]
        },
        {
          id: "pb-c4", source: "slide",
          title: "ห้องว่างในอะพาร์ตเมนต์",
          statement: R`อะพาร์ตเมนต์ 7 ชั้น ชั้นละ 8 ห้อง (56 ห้อง) มีห้องว่าง 2 ห้องแบบสุ่ม ความน่าจะเป็นที่มีห้องว่างอย่างน้อยหนึ่งห้องบนชั้นบนสุด`,
          lean: R`theorem apartment : 1 - (48 / 56 : ℚ) * (47 / 55) = 103 / 385 := by
  sorry`,
          solution: R`  norm_num`,
          paper: [
            R`ส่วนเติมเต็ม: ห้องว่างทั้งสองไม่อยู่ชั้นบนสุด`,
            R`ห้องแรกไม่อยู่ชั้นบน $48/56$ แล้วห้องที่สองไม่อยู่ชั้นบน $47/55$ (มีเงื่อนไข)`,
            R`$$\begin{aligned}P &= 1 - \tfrac{48}{56} \cdot \tfrac{47}{55} \\ &= \tfrac{103}{385} \\ &\approx 0.2675\end{aligned}$$ ∎`
          ],
          hints: ["“อย่างน้อยหนึ่ง” → ใช้ส่วนเติมเต็ม", "ห้องว่างห้องที่สองเลือกจาก 55 ห้องที่เหลือ"],
          leanHints: ["norm_num"]
        },
        {
          id: "pb-c5", source: "slide",
          title: "กฎการคูณ",
          statement: R`ถ้า $P(B) \neq 0$ แล้ว $P(A \cap B) = P(B)\,P(A \mid B)$`,
          prelude: P,
          lean: R`theorem prob_mul_rule {Ω : Type*} (S : Finset Ω) (A B : Ω → Prop)
    [DecidablePred A] [DecidablePred B] (hB : prob S B ≠ 0) :
    prob S (fun x => A x ∧ B x) = prob S B * condProb S A B := by
  sorry`,
          solution: R`  unfold condProb
  field_simp`,
          paper: [R`จากนิยาม $P(A \mid B) = P(A \cap B)/P(B)$ คูณทั้งสองข้างด้วย $P(B) \neq 0$ ∎`],
          hints: ["คูณนิยามด้วย P(B)"],
          leanHints: ["unfold condProb แล้ว field_simp (ใช้ hB : prob S B ≠ 0 ตัดตัวส่วน)"]
        }
      ]
    },

    // ───────────────────────────── BAYES ─────────────────────────────
    {
      id: "bayes",
      name: "Total Probability and Bayes' Rule",
      th: "ความน่าจะเป็นรวม และกฎของเบย์",
      idea: "ถ้า S₁, …, Sₖ แบ่งปริภูมิตัวอย่างออกเป็นส่วนที่ไม่ซ้อนกันและครอบคลุมทั้งหมด ความน่าจะเป็นของ A คือผลรวมของ A ในแต่ละส่วน (Law of Total Probability) กฎของเบย์กลับทิศเงื่อนไข: จาก P(A | Sᵢ) ที่รู้ หา P(Sᵢ | A) ที่ต้องการ",
      form: R`$$P(A) = \sum_i P(S_i)\,P(A \mid S_i), \qquad P(S_i \mid A) = \frac{P(S_i)\,P(A \mid S_i)}{\sum_j P(S_j)\,P(A \mid S_j)}$$`,
      leanPattern: "โจทย์ตัวเลข: เขียนสูตรเป็นเศษส่วน แล้ว norm_num · ทฤษฎีบท: unfold → field_simp",
      example: {
        title: "ตัวอย่างจากสไลด์: โรคหายาก",
        statement: R`โรคหนึ่งพบ 1 ใน 1000 คน ชุดตรวจให้ผลบวก 99% เมื่อป่วยจริง และให้ผลบวกลวง 2% เมื่อไม่ป่วย ถ้าตรวจได้ผลบวก ความน่าจะเป็นที่ป่วยจริงเท่ากับเท่าไร`,
        paper: [
          R`$P(D) = 0.001$, $P(+ \mid D) = 0.99$, $P(+ \mid D^c) = 0.02$`,
          R`ความน่าจะเป็นรวม: $$\begin{aligned}P(+) &= 0.001 \times 0.99 + 0.999 \times 0.02 \\ &= 0.020979\end{aligned}$$`,
          R`เบย์: $$\begin{aligned}P(D \mid +) &= \dfrac{0.00099}{0.020979} \\ &= \dfrac{11}{233} \\ &\approx 0.0472\end{aligned}$$ — ผลบวกแล้วป่วยจริงเพียง 4.7% ∎`
        ],
        lean: R`theorem rare_disease :
    (1 / 1000 : ℚ) * (99 / 100) / ((1 / 1000) * (99 / 100) + (999 / 1000) * (2 / 100))
      = 11 / 233 := by
  norm_num`
      },
      exercises: [
        {
          id: "pb-y1", source: "slide",
          title: "กฎของเบย์",
          statement: R`ถ้า $P(A) \neq 0$ และ $P(B) \neq 0$ แล้ว $P(B \mid A) = \dfrac{P(A \mid B)\,P(B)}{P(A)}$`,
          prelude: P,
          lean: R`theorem bayes {Ω : Type*} (S : Finset Ω) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    (hA : prob S A ≠ 0) (hB : prob S B ≠ 0) :
    condProb S B A = condProb S A B * prob S B / prob S A := by
  sorry`,
          solution: R`  unfold condProb
  have e : prob S (fun x => B x ∧ A x) = prob S (fun x => A x ∧ B x) := by
    unfold prob
    simp only [and_comm]
  rw [e]
  field_simp`,
          paper: [
            R`จากกฎการคูณ: $P(A \cap B) = P(A)\,P(B \mid A) = P(B)\,P(A \mid B)$`,
            R`หารด้วย $P(A)$ ได้ $P(B \mid A) = P(A \mid B)\,P(B) / P(A)$ ∎`
          ],
          hints: ["เขียน P(A ∩ B) สองแบบด้วยกฎการคูณ", "B ∩ A = A ∩ B"],
          leanHints: [
            "หลัง unfold condProb ต้องแสดงว่า prob S (B ∧ A) = prob S (A ∧ B) ก่อน — ใช้ simp only [and_comm]",
            "จากนั้น field_simp"
          ]
        },
        {
          id: "pb-y2", source: "slide",
          title: "ช่องสัญญาณไบนารี",
          statement: R`ส่งบิต 0 ด้วยความน่าจะเป็น 0.6 และบิต 1 ด้วย 0.4 ถ้าส่ง 0 จะรับได้ 0 ด้วยความน่าจะเป็น 0.9 ถ้าส่ง 1 จะรับผิดเป็น 0 ด้วยความน่าจะเป็น 0.2 จงหา $P(\text{รับ } 0)$ และ $P(\text{ส่ง } 0 \mid \text{รับ } 0)$`,
          lean: R`theorem binary_channel :
    (6 / 10 : ℚ) * (9 / 10) + (4 / 10) * (2 / 10) = 31 / 50 ∧
    (6 / 10 : ℚ) * (9 / 10) / ((6 / 10) * (9 / 10) + (4 / 10) * (2 / 10)) = 27 / 31 := by
  sorry`,
          solution: R`  constructor <;> norm_num`,
          paper: [
            R`ความน่าจะเป็นรวม: $$\begin{aligned}P(R_0) &= 0.6 \times 0.9 + 0.4 \times 0.2 \\ &= 0.54 + 0.08 \\ &= 0.62\end{aligned}$$`,
            R`เบย์: $$\begin{aligned}P(S_0 \mid R_0) &= 0.54 / 0.62 \\ &= 27/31 \\ &\approx 0.871\end{aligned}$$ ∎`
          ],
          hints: ["รับ 0 ได้สองทาง: ส่ง 0 แล้วรับถูก หรือส่ง 1 แล้วรับผิด"],
          leanHints: ["constructor <;> norm_num (ใช้ norm_num กับทั้งสองเป้าหมาย)"]
        },
        {
          id: "pb-y3", source: "slide",
          title: "การสำรวจแหล่งน้ำมัน",
          statement: R`โอกาสพบน้ำมันก่อนทดสอบ 40% การทดสอบแผ่นดินไหวให้ผลบวก 80% เมื่อมีน้ำมัน และ 10% เมื่อไม่มี ถ้าผลทดสอบเป็นบวก ความน่าจะเป็นที่มีน้ำมัน`,
          lean: R`theorem oil_test :
    (4 / 10 : ℚ) * (8 / 10) / ((4 / 10) * (8 / 10) + (6 / 10) * (1 / 10)) = 16 / 19 := by
  sorry`,
          solution: R`  norm_num`,
          note: "ตัวเลขความแม่นยำของการทดสอบในข้อนี้กำหนดขึ้นเพื่อฝึก (สไลด์ให้เฉพาะ prior 40%)",
          paper: [
            R`$$\begin{aligned}P(+) &= 0.4 \times 0.8 + 0.6 \times 0.1 \\ &= 0.32 + 0.06 \\ &= 0.38\end{aligned}$$`,
            R`$$\begin{aligned}P(\text{น้ำมัน} \mid +) &= 0.32 / 0.38 \\ &= 16/19 \\ &\approx 0.842\end{aligned}$$ ∎`
          ],
          hints: ["prior คือ P(มีน้ำมัน) = 0.4"],
          leanHints: ["norm_num"]
        },
        {
          id: "pb-y4", source: "slide",
          title: "ครอบครัวลูก 3 คน",
          statement: R`ครอบครัวหนึ่งมีลูก 3 คน (ชาย/หญิงโอกาสเท่ากัน) ถ้ารู้ว่ามีลูกชายอย่างน้อย 1 คน ความน่าจะเป็นที่มีลูกชาย 1 คนและลูกสาว 2 คน`,
          prelude: P,
          lean: R`theorem three_children :
    condProb threeBits
      (fun ω => (Finset.univ.filter (fun i => ω i = true)).card = 1)
      (fun ω => 1 ≤ (Finset.univ.filter (fun i => ω i = true)).card) = 3 / 7 := by
  sorry`,
          solution: R`  unfold condProb
  rw [prob_eq _ _ 3 8 (by decide) (by decide), prob_eq _ _ 7 8 (by decide) (by decide)]
  norm_num`,
          paper: [
            R`ปริภูมิตัวอย่าง $2^3 = 8$ แบบ · มีลูกชายอย่างน้อย 1 คน: $8 - 1 = 7$ แบบ (ตัด หญิง-หญิง-หญิง)`,
            R`ชาย 1 หญิง 2: $\binom{3}{1} = 3$ แบบ ซึ่งอยู่ในเงื่อนไขอยู่แล้ว`,
            R`$P = 3/7$ ∎`
          ],
          hints: ["เงื่อนไขตัดผลลัพธ์ไปกี่แบบ", "true แทนลูกชาย"],
          leanHints: ["|A ∩ B| = 3, |B| = 7, |S| = 8"]
        }
      ]
    }
  ];

  const warmup = {
    id: "pb-w1", source: "extra",
    title: "อุ่นเครื่อง: โยนเหรียญ",
    statement: R`โยนเหรียญ 1 เหรียญ ความน่าจะเป็นที่ได้หัว (true) เท่ากับ $1/2$`,
    prelude: P,
    lean: R`theorem coin_head : prob (Finset.univ : Finset Bool) (fun b => b = true) = 1 / 2 := by
  sorry`,
    solution: R`  rw [prob_eq _ _ 1 2 (by decide) (by decide)]
  norm_num`,
    paper: [R`$S = \{\text{หัว}, \text{ก้อย}\}$, $A = \{\text{หัว}\}$ จึง $P(A) = 1/2$ ∎`],
    hints: ["นับ |A| และ |S|"],
    leanHints: ["rw [prob_eq _ _ 1 2 (by decide) (by decide)] — ใส่ |A| = 1 และ |S| = 2", "แล้ว norm_num"]
  };

  const quiz = [
    { q: R`ทอดลูกเต๋า 2 ลูก ความน่าจะเป็นที่ได้แต้มเหมือนกัน`, options: ["1/36", "1/12", "1/6", "1/3"], answer: 2,
      why: R`แต้มซ้ำ 6 แบบจาก 36: $6/36 = 1/6$` },
    { q: R`โยนเหรียญ 4 เหรียญ ความน่าจะเป็นที่ได้หัวอย่างน้อย 1 เหรียญ`, options: ["1/4", "1/2", "15/16", "1/16"], answer: 2,
      why: R`ส่วนเติมเต็ม: $1 - (1/2)^4 = 15/16$` },
    { q: R`$P(A) = 0.5$, $P(B) = 0.4$, $P(A \cap B) = 0.2$ แล้ว $P(A \cup B) = \;?$`, options: ["0.9", "0.7", "0.2", "0.6"], answer: 1,
      why: R`$0.5 + 0.4 - 0.2 = 0.7$` },
    { q: R`จากข้อก่อนหน้า $A$ กับ $B$ เป็นอิสระกันหรือไม่`, options: ["อิสระ", "ไม่อิสระ"], answer: 0,
      why: R`$$\begin{aligned}P(A)P(B) &= 0.5 \times 0.4 \\ &= 0.2 \\ &= P(A \cap B)\end{aligned}$$` },
    { q: R`$P(A \cap B) = 0.12$, $P(B) = 0.3$ แล้ว $P(A \mid B) = \;?$`, options: ["0.036", "0.4", "0.25", "0.18"], answer: 1,
      why: R`$0.12 / 0.3 = 0.4$` },
    { q: R`ถ้า $A$ กับ $B$ เกิดพร้อมกันไม่ได้ และ $P(A), P(B) > 0$ แล้ว $A$ กับ $B$`, options: ["อิสระกันเสมอ", "ไม่อิสระกันเสมอ", "บอกไม่ได้"], answer: 1,
      why: R`$P(A \cap B) = 0 \neq P(A)P(B) > 0$` },
    { q: R`ตู้มีลูกบอลแดง 3 ลูก ขาว 2 ลูก หยิบ 2 ลูกไม่ใส่คืน ความน่าจะเป็นที่ได้แดงทั้งคู่`, options: ["9/25", "3/10", "6/25", "1/2"], answer: 1,
      why: R`$\tfrac{3}{5} \cdot \tfrac{2}{4} = \tfrac{3}{10}$ (หรือ $\binom{3}{2}/\binom{5}{2} = 3/10$)` },
    { q: R`โรงงาน 2 แห่งผลิตสินค้า 60% และ 40% มีของเสีย 1% และ 3% ตามลำดับ สุ่มสินค้า 1 ชิ้น ความน่าจะเป็นที่เป็นของเสีย`, options: ["0.04", "0.018", "0.02", "0.012"], answer: 1,
      why: R`ความน่าจะเป็นรวม: $0.6 \times 0.01 + 0.4 \times 0.03 = 0.018$` },
    { q: R`จากข้อก่อนหน้า ถ้าได้ของเสีย ความน่าจะเป็นที่มาจากโรงงานที่สอง`, options: ["0.4", "0.5", "2/3", "0.012"], answer: 2,
      why: R`เบย์: $0.012 / 0.018 = 2/3$` },
    { q: R`ไพ่ 5 ใบจากสำรับ 52 ใบ มีทั้งหมดกี่มือ`, options: ["52⁵", "52!/47!", "C(52, 5) = 2,598,960", "5!"], answer: 2,
      why: "ลำดับของไพ่ในมือไม่สำคัญ จึงเป็นการจัดหมู่" }
  ];

  const defs = [
    { term: "Sample space S", def: "เซตของผลลัพธ์ทั้งหมดของการทดลอง" },
    { term: "Event", def: "เซตย่อยของ S" },
    { term: "P(A) (โอกาสเท่ากัน)", def: R`$n_A / N$ — ในบทนี้: <code>prob S A</code>` },
    { term: "Mutually exclusive", def: R`$A \cap B = \varnothing$ จึง $P(A \cap B) = 0$` },
    { term: "Conditional", def: R`$P(A \mid B) = P(A \cap B)/P(B)$ — <code>condProb S A B</code>` },
    { term: "Independent", def: R`$P(A \cap B) = P(A)P(B)$` },
    { term: "Bayes' Rule", def: R`$P(S_i \mid A) = P(S_i)P(A \mid S_i) / \sum_j P(S_j)P(A \mid S_j)$` },
    { term: "prob_eq", def: R`ทฤษฎีบทที่ให้ไว้: ถ้า $|A| = n_A$ และ $|S| = N$ แล้ว <code>prob S A = nA / N</code>` }
  ];

  const tactics = [
    ["rw [prob_eq _ _ nA N (by decide) (by decide)]", "แทน P(A) ด้วย nA / N — decide ตรวจว่านับ nA และ N ถูก", "P(A) = nA / N"],
    ["norm_num", "คำนวณและลดรูปเศษส่วน", "คำนวณ"],
    ["norm_num [Nat.factorial]", "คำนวณโดยเปิดนิยาม factorial", "คำนวณ n!"],
    ["unfold condProb", "เปิดนิยาม P(A | B) เป็น P(A ∩ B) / P(B)", "ใช้นิยาม"],
    ["field_simp", "คูณตัวส่วนออก (ต้องรู้ว่าตัวส่วน ≠ 0)", "คูณไขว้"],
    ["exact_mod_cast h", "แปลงสมการจำนวนนับ h เป็นสมการใน ℚ", "มองจำนวนนับเป็นจำนวนตรรกยะ"],
    ["constructor <;> norm_num", "แยก ∧ แล้วใช้ norm_num กับทุกเป้าหมาย", "ทำทีละส่วน"],
    ["linarith", "ปิดสมการ/อสมการเชิงเส้นจากสมมติฐาน", "จัดรูป"]
  ];

  const symbols = [
    ["\\and", "∧"], ["\\or", "∨"], ["\\neg", "¬"], ["\\ne", "≠"], ["\\Q", "ℚ"], ["\\N", "ℕ"],
    ["\\times", "×"], ["\\x", "×"], ["\\O", "Ω"], ["\\le", "≤"], ["\\l", "←"]
  ];

  window.CHAPTER_DATA.probability = {
    id: "probability", no: 6, title: "Probability",
    sections, quiz, defs, tactics, warmup, preludes,
    preludeNames: { prob: "prob, condProb, prob_eq, twoDice, cardDeck, threeBits" },
    quizTitle: "โจทย์ความน่าจะเป็น",
    quizSubtitle: "กฎการบวก ส่วนเติมเต็ม ความน่าจะเป็นแบบมีเงื่อนไข และเบย์",
    intro: {
      title: "Lean สำหรับความน่าจะเป็น",
      subtitle: "ความน่าจะเป็นแบบผลลัพธ์มีโอกาสเท่ากัน = นับ แล้วหาร",
      lead: R`ถ้ายังไม่เคยใช้ Lean ให้เริ่มที่หน้า <a href="proofs.html#lean">เริ่มต้นกับ Lean ของบทที่ 3</a> ก่อน`,
      symbols,
      tacticsTitle: "คำสั่งที่ใช้ในบทนี้",
      after: R`<p><b>นิยามที่ให้ไว้ในบทนี้</b> (อยู่ในโค้ดทั้งไฟล์ของแต่ละข้อ): <code>prob S A</code> = P(A) บนปริภูมิตัวอย่าง <code>S</code>, <code>condProb S A B</code> = P(A | B), ปริภูมิตัวอย่าง <code>twoDice</code> (ลูกเต๋าสองลูก), <code>cardDeck</code> (ไพ่ 52 ใบ) และ <code>threeBits</code> (เหรียญ 3 เหรียญ / ลูก 3 คน) — เหตุการณ์เขียนเป็นเงื่อนไข เช่น <code>fun d => d.1 + d.2 = 7</code></p>`
    }
  };
})();
