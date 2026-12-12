// ข้อมูลแบบฝึกหัดบท "Counting" (เขียนบทพิสูจน์ด้วย Lean 4)
// โครงสร้างข้อมูลเหมือนบทที่ 3 (ดูคำอธิบายฟิลด์ใน proofs-data.js)
(function () {
  const R = String.raw;

  const sections = [
    // ───────────────────────────── SUM & PRODUCT ─────────────────────────────
    {
      id: "product",
      name: "Rules of Sum and Product",
      th: "หลักการบวกและหลักการคูณ",
      idea: "ถ้างานแบ่งเป็นกรณีที่เกิดพร้อมกันไม่ได้ จำนวนวิธีรวมคือผลบวกของแต่ละกรณี (หลักการบวก) ถ้างานต้องทำต่อเนื่องเป็นขั้น ๆ จำนวนวิธีรวมคือผลคูณของจำนวนวิธีในแต่ละขั้น (หลักการคูณ) ในภาษาเซต: หลักการบวกคือ |A ∪ B| เมื่อ A, B ไม่มีสมาชิกร่วม และหลักการคูณคือ |A × B|",
      form: R`$$\text{Rule of Sum: } |A \cup B| = |A| + |B| \;\;(A \cap B = \varnothing) \qquad \text{Rule of Product: } |A \times B| = |A| \cdot |B|$$`,
      leanPattern: "Finset.card_product · Finset.card_union_add_card_inter · norm_num / decide ตรวจผลคำนวณ",
      example: {
        title: "ตัวอย่างจากสไลด์: เดินทาง X → Y → Z",
        statement: R`จาก X ไป Y มีรถ 3 สายหรือเรือ 2 ลำ และจาก Y ไป Z มีรถ 4 สายหรือเรือ 5 ลำ เดินทางจาก X ไป Z ผ่าน Y ได้กี่วิธี`,
        paper: [
          R`ช่วง X → Y: รถหรือเรือ เลือกได้อย่างใดอย่างหนึ่ง (หลักการบวก) $3 + 2 = 5$ วิธี`,
          R`ช่วง Y → Z: $4 + 5 = 9$ วิธี`,
          R`ต้องเดินทางทั้งสองช่วงต่อกัน (หลักการคูณ) $5 \times 9 = 45$ วิธี ∎`
        ],
        lean: R`theorem route_count : (Finset.range 5 ×ˢ Finset.range 9).card = 45 := by
  -- เส้นทางทั้งหมด = คู่ (วิธีช่วงแรก, วิธีช่วงที่สอง) = ผลคูณคาร์ทีเซียน
  rw [Finset.card_product, Finset.card_range, Finset.card_range]`
      },
      exercises: [
        {
          id: "ct-p1", source: "slide",
          title: "รหัส PIN 4–6 หลัก",
          statement: R`รหัส PIN ยาว 4, 5 หรือ 6 หลัก แต่ละหลักเป็นเลข 0–9 มีทั้งหมดกี่แบบ`,
          lean: R`theorem pin_count : 10 ^ 4 + 10 ^ 5 + 10 ^ 6 = 1110000 := by
  sorry`,
          solution: R`  norm_num`,
          note: "Lean ตรวจเฉพาะการคำนวณ ส่วนที่สำคัญคือการให้เหตุผลบนกระดาษว่าทำไมได้นิพจน์ 10⁴ + 10⁵ + 10⁶",
          paper: [
            R`PIN ยาว $n$ หลัก: แต่ละหลักเลือกได้ 10 แบบ (หลักการคูณ) $10^n$ แบบ`,
            R`ความยาว 4, 5, 6 เกิดพร้อมกันไม่ได้ (หลักการบวก) $10^4 + 10^5 + 10^6 = 1{,}110{,}000$ แบบ ∎`
          ],
          hints: ["แยกกรณีตามความยาว", "ในแต่ละกรณีใช้หลักการคูณ"],
          leanHints: ["norm_num คำนวณให้"]
        },
        {
          id: "ct-p2", source: "slide",
          title: "รหัสผ่านต้องมีตัวเลข",
          statement: R`รหัสผ่านยาว 6–8 ตัว แต่ละตัวเป็นอักษรตัวพิมพ์ใหญ่ (26 ตัว) หรือตัวเลข (10 ตัว) และต้องมีตัวเลขอย่างน้อย 1 ตัว มีทั้งหมดกี่แบบ`,
          lean: R`theorem password_count :
    (36 ^ 6 - 26 ^ 6) + (36 ^ 7 - 26 ^ 7) + (36 ^ 8 - 26 ^ 8) = 2684483063360 := by
  sorry`,
          solution: R`  norm_num`,
          paper: [
            R`ความยาว $n$: ทั้งหมด $36^n$ แบบ ลบแบบที่ไม่มีตัวเลขเลย (อักษรล้วน) $26^n$ แบบ`,
            R`ได้ $36^n - 26^n$ แบบ (นับส่วนเติมเต็ม)`,
            R`รวม $n = 6, 7, 8$ ด้วยหลักการบวก ได้ $2{,}684{,}483{,}063{,}360$ แบบ ∎`
          ],
          hints: ["“อย่างน้อย 1 ตัว” นับตรง ๆ ยาก ลองนับส่วนเติมเต็ม", "ทั้งหมด − ไม่มีตัวเลขเลย"],
          leanHints: ["norm_num"]
        },
        {
          id: "ct-p3", source: "extra",
          title: "หลักการคูณในภาษาเซต",
          statement: R`ถ้า $|A| = 3$ และ $|B| = 4$ แล้ว $|A \times B| = 12$`,
          lean: R`theorem card_product_example (A B : Finset ℕ) (hA : A.card = 3) (hB : B.card = 4) :
    (A ×ˢ B).card = 12 := by
  sorry`,
          solution: R`  rw [Finset.card_product, hA, hB]`,
          paper: [R`สมาชิกของ $A \times B$ คือคู่ $(a, b)$: เลือก $a$ ได้ 3 แบบ แต่ละแบบเลือก $b$ ได้ 4 แบบ รวม $3 \times 4 = 12$ ∎`],
          hints: ["นับคู่อันดับ (a, b)"],
          leanHints: ["Finset.card_product : (s ×ˢ t).card = s.card * t.card", "rw [Finset.card_product, hA, hB]"]
        },
        {
          id: "ct-p4", source: "extra",
          title: "หลักการบวกในภาษาเซต",
          statement: R`ถ้า $A$ และ $B$ ไม่มีสมาชิกร่วม (disjoint) แล้ว $|A \cup B| = |A| + |B|$`,
          lean: R`theorem rule_of_sum (A B : Finset ℕ) (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card := by
  sorry`,
          solution: R`  have h1 := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.card_empty] at h1
  omega`,
          paper: [
            R`จาก $|A \cup B| + |A \cap B| = |A| + |B|$ (บทที่ 2)`,
            R`disjoint แปลว่า $A \cap B = \varnothing$ จึง $|A \cap B| = 0$ ได้ $|A \cup B| = |A| + |B|$ ∎`
          ],
          hints: ["ใช้สูตร |A ∪ B| + |A ∩ B| = |A| + |B| จากบทที่ 2"],
          leanHints: [
            "have h1 := Finset.card_union_add_card_inter A B",
            "Finset.disjoint_iff_inter_eq_empty.mp h : A ∩ B = ∅ แล้ว Finset.card_empty : (∅).card = 0",
            "rw […] at h1 แล้ว omega"
          ]
        }
      ]
    },

    // ───────────────────────────── PERM & COMB ─────────────────────────────
    {
      id: "permcomb",
      name: "Permutation and Combination",
      th: "การเรียงสับเปลี่ยนและการจัดหมู่",
      idea: "การเรียงสับเปลี่ยน (ลำดับสำคัญ) เลือก r สิ่งจาก n สิ่งแล้วเรียงได้ ⁿPᵣ วิธี การจัดหมู่ (ลำดับไม่สำคัญ) ได้ ⁿCᵣ วิธี ถ้ามีของซ้ำกัน ให้หารด้วยจำนวนวิธีสลับของที่ซ้ำ ใน Lean ⁿPᵣ คือ Nat.descFactorial n r และ ⁿCᵣ คือ Nat.choose n r",
      form: R`$$ {}^nP_r = \frac{n!}{(n - r)!} \qquad {}^nC_r = \binom{n}{r} = \frac{n!}{r!\,(n - r)!} \qquad \text{ของซ้ำ: } \frac{n!}{n_1!\, n_2! \cdots n_k!}$$`,
      leanPattern: "Nat.choose n r · Nat.factorial n · decide คำนวณ · Nat.choose_symm / Nat.choose_succ_succ",
      example: {
        title: "ตัวอย่าง: ⁵P₂ คือจำนวนฟังก์ชันหนึ่งต่อหนึ่ง",
        statement: R`จำนวนวิธีเลือกของ 2 ชิ้นจาก 5 ชิ้นแล้วเรียงลำดับ เท่ากับจำนวนฟังก์ชันหนึ่งต่อหนึ่งจากเซต 2 สมาชิกไปเซต 5 สมาชิก จงแสดงว่าเท่ากับ 20`,
        paper: [
          R`ตำแหน่งแรกเลือกได้ 5 แบบ ตำแหน่งที่สองเลือกได้ 4 แบบ (ห้ามซ้ำ)`,
          R`$$\begin{aligned}{}^5P_2 &= 5 \times 4 \\ &= \dfrac{5!}{3!} \\ &= 20\end{aligned}$$`,
          R`การเลือกแบบห้ามซ้ำ = ฟังก์ชัน $\{1, 2\} \to \{1, \dots, 5\}$ ที่เป็น injective (บทที่ 2) ∎`
        ],
        lean: R`theorem perm_5_2 : Fintype.card (Fin 2 ↪ Fin 5) = 20 := by
  -- Fin 2 ↪ Fin 5 คือฟังก์ชันหนึ่งต่อหนึ่ง จำนวน = 5P2 = descFactorial 5 2
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rfl`
      },
      exercises: [
        {
          id: "ct-c1", source: "slide",
          title: "จัดเรียงตัวอักษร READER",
          statement: R`จัดเรียงตัวอักษรของคำว่า READER ได้กี่แบบ`,
          lean: R`theorem reader_count : Nat.factorial 6 / (Nat.factorial 2 * Nat.factorial 2) = 180 := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`READER มี 6 ตัวอักษร: R ซ้ำ 2, E ซ้ำ 2, A 1, D 1`,
            R`$$\begin{aligned}\dfrac{6!}{2!\,2!\,1!\,1!} &= \dfrac{720}{4} \\ &= 180\end{aligned}$$ แบบ ∎`
          ],
          hints: ["นับตัวอักษรที่ซ้ำกัน", "หารด้วยจำนวนวิธีสลับตัวที่ซ้ำ"],
          leanHints: ["decide คำนวณ factorial ของจำนวนเล็ก ๆ ได้"]
        },
        {
          id: "ct-c2", source: "slide",
          title: "ORANGE พยัญชนะอยู่ตำแหน่งคู่",
          statement: R`จัดเรียงตัวอักษรของ ORANGE โดยให้พยัญชนะอยู่ในตำแหน่งคู่ (2, 4, 6) ได้กี่แบบ`,
          lean: R`theorem orange_count : Nat.factorial 3 * Nat.factorial 3 = 36 := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`พยัญชนะ R, N, G วางในตำแหน่ง 2, 4, 6 ได้ $3!$ แบบ`,
            R`สระ O, A, E วางในตำแหน่ง 1, 3, 5 ได้ $3!$ แบบ`,
            R`หลักการคูณ: $3! \times 3! = 36$ แบบ ∎`
          ],
          hints: ["แยกจัดพยัญชนะกับสระ แล้วคูณกัน"],
          leanHints: ["decide"]
        },
        {
          id: "ct-c3", source: "slide",
          title: "กรรมการที่มีชายอย่างน้อย 3 คน",
          statement: R`เลือกกรรมการ 5 คนจากชาย 7 คนและหญิง 6 คน โดยมีชายอย่างน้อย 3 คน ได้กี่วิธี`,
          lean: R`theorem committee_count :
    Nat.choose 7 3 * Nat.choose 6 2 + Nat.choose 7 4 * Nat.choose 6 1
      + Nat.choose 7 5 * Nat.choose 6 0 = 756 := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`ชาย 3 หญิง 2: $$\begin{aligned}\binom{7}{3}\binom{6}{2} &= 35 \times 15 \\ &= 525\end{aligned}$$`,
            R`ชาย 4 หญิง 1: $$\begin{aligned}\binom{7}{4}\binom{6}{1} &= 35 \times 6 \\ &= 210\end{aligned}$$`,
            R`ชาย 5 หญิง 0: $\binom{7}{5}\binom{6}{0} = 21$ รวม $525 + 210 + 21 = 756$ วิธี ∎`
          ],
          hints: ["แยกกรณีตามจำนวนชาย 3, 4, 5", "แต่ละกรณีใช้หลักการคูณ แล้วบวกกัน"],
          leanHints: ["decide (Nat.choose ของจำนวนเล็กคำนวณได้)"]
        },
        {
          id: "ct-c4", source: "extra",
          title: "สมมาตรของการจัดหมู่",
          statement: R`$\binom{n}{r} = \binom{n}{n - r}$ เมื่อ $r \le n$`,
          lean: R`theorem choose_symm' (n r : ℕ) (h : r ≤ n) : n.choose r = n.choose (n - r) := by
  sorry`,
          solution: R`  exact (Nat.choose_symm h).symm`,
          paper: [R`การเลือก $r$ สิ่งที่<b>เอา</b> เท่ากับการเลือก $n - r$ สิ่งที่<b>ไม่เอา</b> จึงมีจำนวนวิธีเท่ากัน ∎`],
          hints: ["เลือกสิ่งที่เอา กับ เลือกสิ่งที่ทิ้ง"],
          leanHints: ["Nat.choose_symm h : n.choose (n - r) = n.choose r", "ใช้ .symm กลับข้าง (หรือลอง exact?)"]
        },
        {
          id: "ct-c5", source: "extra",
          title: "กฎของปาสคาล",
          statement: R`$\binom{n+1}{k+1} = \binom{n}{k} + \binom{n}{k+1}$`,
          lean: R`theorem pascal (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
  sorry`,
          solution: R`  exact Nat.choose_succ_succ n k`,
          paper: [
            R`เลือก $k + 1$ สิ่งจาก $n + 1$ สิ่ง พิจารณาสิ่งพิเศษหนึ่งชิ้น $x$`,
            R`กรณีเลือก $x$: เลือกอีก $k$ จาก $n$ ได้ $\binom{n}{k}$ · กรณีไม่เลือก $x$: เลือก $k + 1$ จาก $n$ ได้ $\binom{n}{k+1}$ รวมด้วยหลักการบวก ∎`
          ],
          hints: ["แยกกรณีว่าเลือกสิ่งชิ้นหนึ่งที่กำหนดหรือไม่"],
          leanHints: ["นี่คือนิยามแบบเวียนเกิดของ Nat.choose — ทฤษฎีบทชื่อ Nat.choose_succ_succ"]
        },
        {
          id: "ct-c6", source: "extra",
          title: "ผลบวกของสัมประสิทธิ์ทวินาม",
          statement: R`$\displaystyle\sum_{k=0}^{n} \binom{n}{k} = 2^n$`,
          lean: R`theorem sum_choose (n : ℕ) : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := by
  sorry`,
          solution: R`  exact Nat.sum_range_choose n`,
          paper: [
            R`ซ้าย: นับเซตย่อยของเซตขนาด $n$ แยกตามจำนวนสมาชิก $k = 0, 1, \dots, n$`,
            R`ขวา: จำนวนเซตย่อยทั้งหมด $|P(S)| = 2^n$ (บทที่ 2) นับสิ่งเดียวกันจึงเท่ากัน ∎`
          ],
          hints: ["ทั้งสองข้างนับจำนวนเซตย่อยของเซตขนาด n"],
          leanHints: ["ลอง exact? — ทฤษฎีบทชื่อ Nat.sum_range_choose"]
        }
      ]
    },

    // ───────────────────────────── PIGEONHOLE ─────────────────────────────
    {
      id: "pigeonhole",
      name: "Pigeonhole Principle",
      th: "หลักรังนกพิราบ",
      idea: "ถ้ามีนก n ตัวแต่มีรัง m รัง โดย n > m จะมีอย่างน้อยหนึ่งรังที่มีนกมากกว่า 1 ตัว ในภาษาฟังก์ชัน: ฟังก์ชันจากเซตขนาด n ไปเซตขนาด m < n ไม่เป็น injective (มีสองตัวที่ส่งไปค่าเดียวกัน) รูปทั่วไป: ถ้า n > k·m จะมีรังที่มีนกมากกว่า k ตัว",
      form: R`$$|A| > |B| \;\Rightarrow\; \exists\, a \ne a',\; f(a) = f(a') \qquad |A| > k\,|B| \;\Rightarrow\; \exists\, b,\; |f^{-1}(b)| > k$$`,
      leanPattern: "Fintype.exists_ne_map_eq_of_card_lt f (by simp) · Fintype.exists_lt_card_fiber_of_mul_lt_card f (by simp)",
      example: {
        title: "ตัวอย่างจากสไลด์: หยิบไพ่ 5 ใบ",
        statement: R`หยิบไพ่ 5 ใบ จะมีอย่างน้อย 2 ใบที่เป็นดอกเดียวกัน (ไพ่มี 4 ดอก)`,
        paper: [
          R`นก = ไพ่ 5 ใบ, รัง = ดอก 4 ดอก`,
          R`$5 > 4$ จึงมีดอกหนึ่งที่มีไพ่อย่างน้อย 2 ใบ ∎`
        ],
        lean: R`theorem five_cards (suit : Fin 5 → Fin 4) : ∃ a b, a ≠ b ∧ suit a = suit b := by
  -- suit ส่งไพ่แต่ละใบไปยังดอกของมัน และ 4 < 5
  exact Fintype.exists_ne_map_eq_of_card_lt suit (by simp)`
      },
      exercises: [
        {
          id: "ct-h1", source: "slide",
          title: "ชื่อขึ้นต้นด้วยอักษรเดียวกัน",
          statement: R`ห้องเรียนมีนักศึกษา 30 คน จะมีอย่างน้อย 2 คนที่ชื่อ (ภาษาอังกฤษ) ขึ้นต้นด้วยอักษรเดียวกัน`,
          lean: R`theorem same_initial (initial : Fin 30 → Fin 26) :
    ∃ a b, a ≠ b ∧ initial a = initial b := by
  sorry`,
          solution: R`  exact Fintype.exists_ne_map_eq_of_card_lt initial (by simp)`,
          paper: [R`นก = นักศึกษา 30 คน, รัง = อักษร 26 ตัว และ $30 > 26$ ∎`],
          hints: ["ใครคือนก ใครคือรัง"],
          leanHints: ["รูปแบบเดียวกับตัวอย่าง", "(by simp) พิสูจน์ Fintype.card (Fin 26) < Fintype.card (Fin 30)"]
        },
        {
          id: "ct-h2", source: "slide",
          title: "ถุงเท้า 2 สี",
          statement: R`ในลิ้นชักมีถุงเท้าสีดำและสีขาว หยิบ 3 ข้างจะได้อย่างน้อย 2 ข้างที่สีเดียวกัน`,
          lean: R`theorem socks (color : Fin 3 → Bool) : ∃ a b, a ≠ b ∧ color a = color b := by
  sorry`,
          solution: R`  exact Fintype.exists_ne_map_eq_of_card_lt color (by simp)`,
          paper: [R`นก = ถุงเท้า 3 ข้าง, รัง = 2 สี และ $3 > 2$ ∎`],
          hints: ["มีกี่สี"],
          leanHints: ["ใช้ Bool แทนสองสี (Fintype.card Bool = 2)"]
        },
        {
          id: "ct-h3", source: "slide",
          title: "เดือนเกิด",
          statement: R`ในกลุ่มคน 13 คน มีอย่างน้อย 2 คนที่เกิดเดือนเดียวกัน`,
          lean: R`theorem birth_month (month : Fin 13 → Fin 12) :
    ∃ a b, a ≠ b ∧ month a = month b := by
  sorry`,
          solution: R`  exact Fintype.exists_ne_map_eq_of_card_lt month (by simp)`,
          paper: [R`นก = คน 13 คน, รัง = เดือน 12 เดือน และ $13 > 12$ ∎`],
          hints: ["12 เดือน"],
          leanHints: ["Fintype.exists_ne_map_eq_of_card_lt month (by simp)"]
        },
        {
          id: "ct-h4", source: "extra",
          title: "เศษจากการหารด้วย 5",
          statement: R`ในจำนวนนับ 6 จำนวนใด ๆ จะมี 2 จำนวนที่หารด้วย 5 แล้วเหลือเศษเท่ากัน`,
          lean: R`theorem same_remainder (a : Fin 6 → ℕ) : ∃ i j, i ≠ j ∧ a i % 5 = a j % 5 := by
  sorry`,
          solution: R`  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨a i % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5)) (by simp)
  exact ⟨i, j, hij, Fin.mk.inj_iff.mp h⟩`,
          paper: [
            R`เศษจากการหารด้วย 5 มี 5 แบบ: $0, 1, 2, 3, 4$ (รัง)`,
            R`มี 6 จำนวน (นก) และ $6 > 5$ จึงมีสองจำนวนที่เศษเท่ากัน ∎`
          ],
          hints: ["รังคือเศษที่เป็นไปได้"],
          leanHints: [
            "สร้างฟังก์ชันไปยัง Fin 5: fun i => ⟨a i % 5, Nat.mod_lt _ (by norm_num)⟩",
            "obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (ฟังก์ชันนั้น) (by simp)",
            "Fin.mk.inj_iff.mp h : a i % 5 = a j % 5"
          ]
        },
        {
          id: "ct-h5", source: "extra",
          title: "หลักรังนกพิราบแบบทั่วไป",
          statement: R`ใส่ของ 10 ชิ้นลงกล่อง 3 กล่อง จะมีกล่องหนึ่งที่มีของอย่างน้อย 4 ชิ้น`,
          lean: R`theorem general_pigeonhole (box : Fin 10 → Fin 3) :
    ∃ b, 3 < (Finset.univ.filter (fun x => box x = b)).card := by
  sorry`,
          solution: R`  exact Fintype.exists_lt_card_fiber_of_mul_lt_card box (by simp)`,
          paper: [
            R`สมมติ (เพื่อหาข้อขัดแย้ง) ทุกกล่องมีของไม่เกิน 3 ชิ้น จะมีของรวมไม่เกิน $$\begin{aligned}3 \times 3 &= 9 \\ &< 10\end{aligned}$$ ขัดแย้ง`,
            R`ดังนั้นมีกล่องที่มีของอย่างน้อย $\lceil 10/3 \rceil = 4$ ชิ้น ∎`
          ],
          hints: ["ถ้าทุกกล่องมีไม่เกิน 3 ชิ้น รวมได้มากสุดเท่าไร"],
          leanHints: [
            "Fintype.exists_lt_card_fiber_of_mul_lt_card f (h : card β * k < card α) : ∃ y, k < (จำนวนที่ไปถึง y)",
            "(by simp) พิสูจน์ 3 * 3 < 10"
          ]
        }
      ]
    },

    // ───────────────────────────── INCLUSION–EXCLUSION ─────────────────────────────
    {
      id: "inclexcl",
      name: "Inclusion–Exclusion",
      th: "หลักการเพิ่มเข้าตัดออก",
      idea: "เมื่อนับสมาชิกของยูเนียน สมาชิกที่อยู่หลายเซตถูกนับซ้ำ จึงต้องลบส่วนที่ซ้ำ (อินเตอร์เซกชันของสองเซต) แล้วบวกคืนส่วนที่ถูกลบเกิน (อินเตอร์เซกชันของสามเซต) สลับกันไป ใน Lean ตรวจคำตอบได้โดยให้ decide ไล่นับจริงทุกจำนวน",
      form: R`$$|A \cup B| = |A| + |B| - |A \cap B|$$
$$|A \cup B \cup C| = |A| + |B| + |C| - |A \cap B| - |A \cap C| - |B \cap C| + |A \cap B \cap C|$$`,
      leanPattern: "((Finset.Icc 1 n).filter (fun k => …)).card = คำตอบ := by decide",
      example: {
        title: "ตัวอย่างจากสไลด์: พหุคูณของ 2 หรือ 3",
        statement: R`จำนวนเต็ม 1–50 ที่เป็นพหุคูณของ 2 หรือ 3 มีกี่จำนวน`,
        paper: [
          R`$$\begin{aligned}|A_2| &= \lfloor 50/2 \rfloor \\ &= 25\end{aligned}$$, $$\begin{aligned}|A_3| &= \lfloor 50/3 \rfloor \\ &= 16\end{aligned}$$`,
          R`$$\begin{aligned}|A_2 \cap A_3| &= |A_6| \\ &= \lfloor 50/6 \rfloor \\ &= 8\end{aligned}$$`,
          R`$$\begin{aligned}|A_2 \cup A_3| &= 25 + 16 - 8 \\ &= 33\end{aligned}$$ ∎`
        ],
        lean: R`theorem mult_2_or_3 : ((Finset.Icc 1 50).filter (fun n => 2 ∣ n ∨ 3 ∣ n)).card = 33 := by
  -- decide ไล่ตรวจทุกจำนวน 1–50 แล้วนับ — ยืนยันคำตอบจากสูตร
  decide`
      },
      exercises: [
        {
          id: "ct-i1", source: "slide",
          title: "พหุคูณของ 2 หรือ 3 แต่ไม่ใช่ทั้งคู่",
          statement: R`จำนวนเต็ม 1–50 ที่เป็นพหุคูณของ 2 หรือ 3 <b>แต่ไม่ใช่ทั้งคู่</b> มีกี่จำนวน`,
          lean: R`theorem mult_2_xor_3 :
    ((Finset.Icc 1 50).filter (fun n => (2 ∣ n ∨ 3 ∣ n) ∧ ¬ (2 ∣ n ∧ 3 ∣ n))).card = 25 := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`จากตัวอย่าง $|A_2 \cup A_3| = 33$ ต้องตัดตัวที่เป็นพหุคูณของทั้งคู่ออก`,
            R`$33 - 8 = 25$ (หรือ $25 + 16 - 2 \cdot 8$) ∎`
          ],
          hints: ["“แต่ไม่ใช่ทั้งคู่” คือผลต่างสมมาตร A △ B", "|A △ B| = |A| + |B| − 2|A ∩ B|"],
          leanHints: ["decide ไล่นับให้ — แต่ควรได้คำตอบจากสูตรบนกระดาษก่อน"]
        },
        {
          id: "ct-i2", source: "slide",
          title: "จำนวนเฉพาะสัมพัทธ์กับ 70",
          statement: R`จำนวนเต็ม $1 \le n \le 150$ ที่เป็นจำนวนเฉพาะสัมพัทธ์กับ 70 มีกี่จำนวน`,
          lean: R`theorem coprime_70 : ((Finset.Icc 1 150).filter (fun n => Nat.Coprime n 70)).card = 51 := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`$70 = 2 \cdot 5 \cdot 7$ ให้ $A_2, A_5, A_7$ เป็นพหุคูณของ 2, 5, 7: $|A_2| = 75$, $|A_5| = 30$, $|A_7| = 21$`,
            R`$|A_{10}| = 15$, $|A_{14}| = 10$, $|A_{35}| = 4$, $|A_{70}| = 2$`,
            R`$$\begin{aligned}|A_2 \cup A_5 \cup A_7| &= 75 + 30 + 21 - 15 - 10 - 4 + 2 \\ &= 99\end{aligned}$$`,
            R`จำนวนที่เป็นจำนวนเฉพาะสัมพัทธ์กับ 70: $150 - 99 = 51$ ∎`
          ],
          hints: ["แยกตัวประกอบ 70", "นับตัวที่หารด้วย 2, 5 หรือ 7 ลงตัวด้วยหลักการเพิ่มเข้าตัดออก แล้วนับส่วนเติมเต็ม"],
          leanHints: ["decide"]
        },
        {
          id: "ct-i3", source: "extra",
          title: "ไม่หารด้วย 2, 3 และ 5",
          statement: R`จำนวนเต็ม 1–100 ที่ไม่หารด้วย 2, 3 และ 5 ลงตัวเลย มีกี่จำนวน`,
          lean: R`theorem not_div_2_3_5 :
    ((Finset.Icc 1 100).filter (fun n => ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 5 ∣ n)).card = 26 := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`$|A_2| = 50$, $|A_3| = 33$, $|A_5| = 20$, $|A_6| = 16$, $|A_{10}| = 10$, $|A_{15}| = 6$, $|A_{30}| = 3$`,
            R`$$\begin{aligned}|A_2 \cup A_3 \cup A_5| &= 50 + 33 + 20 - 16 - 10 - 6 + 3 \\ &= 74\end{aligned}$$`,
            R`ไม่หารด้วยตัวใดเลย: $100 - 74 = 26$ ∎`
          ],
          hints: ["นับส่วนเติมเต็ม", "ใช้สูตรสามเซต"],
          leanHints: ["decide"]
        },
        {
          id: "ct-i4", source: "slide",
          title: "พิสูจน์สูตรสามเซต",
          statement: R`จงพิสูจน์หลักการเพิ่มเข้าตัดออกสำหรับสามเซต (เขียนโดยย้ายพจน์ลบไปอีกข้าง): $|A \cup B \cup C| + |A \cap B| + |A \cap C| + |B \cap C| = |A| + |B| + |C| + |A \cap B \cap C|$`,
          lean: R`theorem incl_excl_three {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      = A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  sorry`,
          solution: R`  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [e1] at h1
  rw [e2] at h3
  omega`,
          note: "เขียนสูตรแบบไม่มีการลบ เพราะการลบใน ℕ ติดที่ 0 ทำให้จัดการยากกว่า",
          paper: [
            R`ใช้สูตรสองเซตกับ $(A \cup B)$ และ $C$: $|A \cup B \cup C| + |(A \cup B) \cap C| = |A \cup B| + |C|$`,
            R`$(A \cup B) \cap C = (A \cap C) \cup (B \cap C)$ (การแจกแจง) ใช้สูตรสองเซตอีกครั้ง: $|(A \cap C) \cup (B \cap C)| = |A \cap C| + |B \cap C| - |A \cap B \cap C|$`,
            R`และ $|A \cup B| = |A| + |B| - |A \cap B|$ แทนค่าแล้วจัดรูปได้สูตร ∎`
          ],
          hints: ["มอง A ∪ B เป็นเซตเดียว แล้วใช้สูตรสองเซตกับ C", "(A ∪ B) ∩ C แจกแจงได้", "ใช้สูตรสองเซตทั้งหมด 3 ครั้ง"],
          leanHints: [
            "Finset.card_union_add_card_inter s t : (s ∪ t).card + (s ∩ t).card = s.card + t.card",
            "เตรียมสมการสามอันด้วย have แล้วพิสูจน์เซตเท่ากันสองอันด้วย ext x; simp only […]; tauto",
            "rw ให้สมการใช้พจน์เดียวกัน แล้ว omega รวมทั้งหมด"
          ]
        }
      ]
    }
  ];

  const warmup = {
    id: "ct-w1", source: "extra",
    title: "อุ่นเครื่อง: นับพหุคูณของ 3",
    statement: R`จำนวนเต็ม 1–100 ที่หารด้วย 3 ลงตัวมี 33 จำนวน`,
    lean: R`theorem mult_3_count : ((Finset.Icc 1 100).filter (fun n => 3 ∣ n)).card = 33 := by
  sorry`,
    solution: R`  decide`,
    paper: [R`พหุคูณของ 3 คือ $3, 6, \dots, 99 = 3 \cdot 33$ จึงมี $\lfloor 100/3 \rfloor = 33$ จำนวน ∎`],
    hints: ["⌊100/3⌋"],
    leanHints: ["Finset.Icc 1 100 คือเซต {1, …, 100} และ .filter เลือกเฉพาะตัวที่หารด้วย 3 ลงตัว", "decide ไล่นับให้"]
  };

  const quiz = [
    { q: R`เลือกประธาน รองประธาน และเลขานุการจากคน 10 คน (ห้ามซ้ำ) ได้กี่วิธี`, options: ["120", "720", "1000", "30"], answer: 1,
      why: R`ลำดับสำคัญ: $$\begin{aligned}{}^{10}P_3 &= 10 \cdot 9 \cdot 8 \\ &= 720\end{aligned}$$` },
    { q: R`เลือกกรรมการ 3 คนจาก 10 คน ได้กี่วิธี`, options: ["120", "720", "1000", "30"], answer: 0,
      why: R`ลำดับไม่สำคัญ: $$\begin{aligned}\binom{10}{3} &= 720 / 3! \\ &= 120\end{aligned}$$` },
    { q: R`จัดเรียงตัวอักษรของ BANANA ได้กี่แบบ`, options: ["720", "120", "60", "20"], answer: 2,
      why: R`$\dfrac{6!}{3!\,2!\,1!} = 60$ (A ซ้ำ 3, N ซ้ำ 2)` },
    { q: R`สตริงบิตยาว 8 มีกี่แบบ`, options: ["16", "64", "256", "8!"], answer: 2,
      why: R`แต่ละตำแหน่งเลือก 0 หรือ 1: $2^8 = 256$` },
    { q: R`สตริงบิตยาว 8 ที่มีเลข 1 พอดี 3 ตัว มีกี่แบบ`, options: ["24", "56", "336", "256"], answer: 1,
      why: R`เลือกตำแหน่งของเลข 1: $\binom{8}{3} = 56$` },
    { q: R`ต้องมีคนอย่างน้อยกี่คน จึงรับประกันได้ว่ามี 2 คนเกิดวันเดียวกันของสัปดาห์`, options: ["7", "8", "14", "15"], answer: 1,
      why: "7 วัน (รัง) จึงต้องมีคน 8 คน (นก)" },
    { q: R`ต้องหยิบไพ่อย่างน้อยกี่ใบ จึงรับประกันว่ามีอย่างน้อย 3 ใบดอกเดียวกัน`, options: ["5", "8", "9", "12"], answer: 2,
      why: R`ทั่วไป: ต้องมี $> 2 \times 4$ ใบ คือ 9 ใบ (8 ใบอาจได้ดอกละ 2 ใบพอดี)` },
    { q: R`$|A| = 20$, $|B| = 15$, $|A \cap B| = 5$ แล้ว $|A \cup B| = \;?$`, options: ["35", "30", "40", "25"], answer: 1,
      why: R`$20 + 15 - 5 = 30$` },
    { q: R`จำนวนเต็ม 1–100 ที่หารด้วย 4 หรือ 6 ลงตัว`, options: ["41", "33", "25", "16"], answer: 1,
      why: R`$$\begin{aligned}25 + 16 - \lfloor 100/12 \rfloor &= 41 - 8 \\ &= 33\end{aligned}$$ (ส่วนร่วมคือพหุคูณของ ค.ร.น. = 12 ไม่ใช่ 24)` },
    { q: R`เส้นทางจาก X ไป Z ผ่าน Y เมื่อ X→Y มี 3 ทาง และ Y→Z มี 4 ทาง และมีทางตรง X→Z อีก 2 ทาง`, options: ["9", "12", "14", "24"], answer: 2,
      why: R`ผ่าน Y: $3 \times 4 = 12$ บวกทางตรง 2 (หลักการบวก) = 14` }
  ];

  const defs = [
    { term: "Rule of Sum", def: "งานที่เกิดพร้อมกันไม่ได้: w₁ + w₂ + … + wₙ" },
    { term: "Rule of Product", def: "งานที่ทำต่อเนื่องเป็นขั้น: w₁ × w₂ × … × wₙ" },
    { term: "Permutation", def: R`$ {}^nP_r = n!/(n-r)!$ — ใน Lean: <code>Nat.descFactorial n r</code>` },
    { term: "Combination", def: R`$\binom{n}{r} = n!/(r!(n-r)!)$ — ใน Lean: <code>Nat.choose n r</code>` },
    { term: "Factorial", def: R`$n! = 1 \cdot 2 \cdots n$ — ใน Lean: <code>Nat.factorial n</code>` },
    { term: "Pigeonhole", def: "นก n ตัว รัง m รัง n > m ⇒ มีรังที่มีนก ≥ 2 ตัว" },
    { term: "Inclusion–Exclusion", def: R`$|A \cup B| = |A| + |B| - |A \cap B|$` },
    { term: "นับใน Lean", def: R`<code>((Finset.Icc 1 n).filter P).card</code> = จำนวนเต็ม 1–n ที่สอดคล้องกับ P` }
  ];

  const tactics = [
    ["decide", "ไล่ตรวจทุกกรณีแล้วนับจริง (ใช้กับเซตจำกัดขนาดไม่ใหญ่)", "นับด้วยการแจกแจงทุกกรณี"],
    ["norm_num", "คำนวณนิพจน์ตัวเลข เช่น 10 ^ 4 + 10 ^ 5", "คำนวณ"],
    ["rw [Finset.card_product]", "|A × B| = |A| · |B|", "หลักการคูณ"],
    ["Finset.card_union_add_card_inter", "|A ∪ B| + |A ∩ B| = |A| + |B|", "เพิ่มเข้าตัดออก"],
    ["Fintype.exists_ne_map_eq_of_card_lt f h", "ถ้า |B| < |A| แล้ว f : A → B มีสองตัวที่ส่งไปค่าเดียวกัน", "หลักรังนกพิราบ"],
    ["Fintype.exists_lt_card_fiber_of_mul_lt_card f h", "ถ้า |B| · k < |A| มีค่าที่มีตัวส่งไปถึงมากกว่า k ตัว", "หลักรังนกพิราบทั่วไป"],
    ["(by simp)", "พิสูจน์เงื่อนไขขนาดเช่น Fintype.card (Fin 26) < Fintype.card (Fin 30)", "เทียบจำนวนนกกับรัง"],
    ["exact?", "ค้นหาทฤษฎีบทใน Mathlib เช่น Nat.choose_symm", "อ้างทฤษฎีบท"],
    ["omega", "รวมสมการ/อสมการเชิงเส้นของจำนวนนับ", "จัดรูปสมการ"]
  ];

  const symbols = [
    ["\\times", "×"], ["\\x", "×"], ["\\cup", "∪"], ["\\cap", "∩"], ["\\sum", "∑"], ["\\in", "∈"],
    ["\\ne", "≠"], ["\\ex", "∃"], ["\\<", "⟨"], ["\\>", "⟩"], ["\\N", "ℕ"], ["\\mid", "∣"]
  ];

  window.CHAPTER_DATA.counting = {
    id: "counting", no: 5, title: "Counting",
    sections, quiz, defs, tactics, warmup,
    quizTitle: "โจทย์การนับ",
    quizSubtitle: "เลือกหลักการที่เหมาะสมแล้วคำนวณ",
    intro: {
      title: "Lean สำหรับการนับ",
      subtitle: "ให้เหตุผลบนกระดาษ แล้วให้ Lean นับจริงเพื่อยืนยันคำตอบ",
      lead: R`ถ้ายังไม่เคยใช้ Lean ให้เริ่มที่หน้า <a href="proofs.html#lean">เริ่มต้นกับ Lean ของบทที่ 3</a> ก่อน`,
      symbols,
      tacticsTitle: "คำสั่งและทฤษฎีบทที่ใช้ในบทนี้",
      after: R`<p><b>บทนี้ทำงานอย่างไร:</b> โจทย์คำนวณส่วนใหญ่ Lean ตรวจได้ด้วย <code>decide</code> หรือ <code>norm_num</code> ในบรรทัดเดียว — คะแนนจริงอยู่ที่<b>แนวคิดบนกระดาษ</b> (เกณฑ์รายวิชา: วิธีทำ 80%) ส่วนโจทย์ทฤษฎีบท (หลักการบวก, รังนกพิราบ, สูตรสามเซต) ต้องเขียนบทพิสูจน์จริง</p>`
    }
  };
})();
