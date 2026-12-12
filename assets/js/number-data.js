// ข้อมูลแบบฝึกหัดบท "Number Theory" (เขียนบทพิสูจน์ด้วย Lean 4)
// โครงสร้างข้อมูลเหมือนบทที่ 3 (ดูคำอธิบายฟิลด์ใน proofs-data.js)
// ห่อด้วยฟังก์ชันเพื่อไม่ให้ชื่อตัวแปรชนกับไฟล์ข้อมูลบทอื่นเมื่อโหลดพร้อมกัน (เช่นหน้าแรก)
(function () {
  const R = String.raw;

  const sections = [
    // ───────────────────────────── DIVISIBILITY ─────────────────────────────
    {
      id: "divisibility",
      name: "Divisibility",
      th: "การหารลงตัว",
      idea: "a หาร b ลงตัว เมื่อเขียน b เป็นผลคูณของ a กับจำนวนเต็มได้ ดังนั้นการพิสูจน์เรื่องการหารลงตัวคือการแตกนิยามของสมมติฐานออกมาเป็นสมการ แล้วหาจำนวนเต็ม (พยาน) ที่ทำให้ข้อสรุปเป็นจริง",
      form: R`$$a \mid b \iff \exists k \in \mathbb{Z},\; b = ak \qquad (a \text{ เป็น factor ของ } b,\; b \text{ เป็น multiple ของ } a)$$`,
      warn: R`ระวัง: $a \mid b$ เป็น<b>ประพจน์</b> (จริงหรือเท็จ) ไม่ใช่ตัวเลข ต่างจาก $a / b$ — ใน Lean ต้องพิมพ์ <code>∣</code> ด้วย <code>\mid</code> ไม่ใช่ <code>|</code> บนคีย์บอร์ด`,
      leanPattern: "obtain ⟨k, hk⟩ := h แตกนิยาม → exact ⟨พยาน, by rw [hk]; ring⟩",
      example: {
        title: "ตัวอย่างจากสไลด์: a ∣ b และ a ∣ c ⇒ a ∣ (b + c)",
        statement: R`ให้ $a, b, c$ เป็นจำนวนเต็ม ถ้า $a \mid b$ และ $a \mid c$ แล้ว $a \mid (b + c)$`,
        paper: [
          R`จาก $a \mid b$ และ $a \mid c$ จะได้ $b = ak$ และ $c = al$ สำหรับจำนวนเต็ม $k, l$`,
          R`$$\begin{aligned}b + c &= ak + al \\ &= a(k + l)\end{aligned}$$`,
          R`$k + l$ เป็นจำนวนเต็ม ดังนั้น $a \mid (b + c)$ ∎`
        ],
        lean: R`theorem nt_dvd_add (a b c : ℤ) (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c := by
  -- แตกนิยาม: hk : b = a * k และ hl : c = a * l
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  -- เป้าหมาย ∃ m, b + c = a * m — เลือกพยาน k + l
  exact ⟨k + l, by rw [hk, hl]; ring⟩`
      },
      exercises: [
        {
          id: "nt-d1", source: "slide",
          title: "หารตัวหนึ่งได้ ก็หารผลคูณได้",
          statement: R`ถ้า $a \mid b$ แล้ว $a \mid bc$ สำหรับทุกจำนวนเต็ม $c$`,
          lean: R`theorem nt_dvd_mul_right (a b c : ℤ) (h : a ∣ b) : a ∣ b * c := by
  sorry`,
          solution: R`  obtain ⟨k, hk⟩ := h
  exact ⟨k * c, by rw [hk]; ring⟩`,
          paper: [
            R`$a \mid b$ ดังนั้น $b = ak$ สำหรับจำนวนเต็ม $k$`,
            R`$$\begin{aligned}bc &= (ak)c \\ &= a(kc)\end{aligned}$$ และ $kc$ เป็นจำนวนเต็ม ดังนั้น $a \mid bc$ ∎`
          ],
          hints: ["เขียน b ตามนิยามการหารลงตัว", "คูณทั้งสองข้างด้วย c แล้วจัดให้อยู่ในรูป a × (จำนวนเต็ม)"],
          leanHints: ["obtain ⟨k, hk⟩ := h จะได้ hk : b = a * k", "พยานคือ k * c — ใช้ exact ⟨k * c, by rw [hk]; ring⟩"]
        },
        {
          id: "nt-d2", source: "slide",
          title: "ทุกจำนวนหารตัวเองลงตัว",
          statement: R`$n \mid n$ สำหรับทุกจำนวนเต็ม $n$`,
          lean: R`theorem nt_dvd_refl (n : ℤ) : n ∣ n := by
  sorry`,
          solution: R`  exact ⟨1, by ring⟩`,
          paper: [R`$n = n \cdot 1$ และ $1$ เป็นจำนวนเต็ม ดังนั้น $n \mid n$ ∎`],
          hints: ["ต้องหาจำนวนเต็ม k ที่ n = n · k"],
          leanHints: ["เป้าหมายคือ ∃ k, n = n * k — ไม่มีสมมติฐานให้แตก เลือกพยานได้เลย", "exact ⟨1, by ring⟩"]
        },
        {
          id: "nt-d3", source: "slide",
          title: "หารสองจำนวนได้ ก็หารผลรวมเชิงเส้นได้",
          statement: R`ถ้า $d \mid n$ และ $d \mid m$ แล้ว $d \mid (xm + yn)$ สำหรับทุกจำนวนเต็ม $x, y$`,
          lean: R`theorem nt_dvd_lin (d m n x y : ℤ) (hn : d ∣ n) (hm : d ∣ m) :
    d ∣ x * m + y * n := by
  sorry`,
          solution: R`  obtain ⟨k, hk⟩ := hn
  obtain ⟨l, hl⟩ := hm
  exact ⟨x * l + y * k, by rw [hk, hl]; ring⟩`,
          paper: [
            R`$n = dk$ และ $m = dl$ สำหรับจำนวนเต็ม $k, l$`,
            R`$$\begin{aligned}xm + yn &= x(dl) + y(dk) \\ &= d(xl + yk)\end{aligned}$$ ดังนั้น $d \mid (xm + yn)$ ∎`
          ],
          hints: ["แตกนิยามของ d ∣ n และ d ∣ m ด้วยตัวแปรคนละตัว", "แทนค่าแล้วดึง d ออกเป็นตัวร่วม"],
          leanHints: ["แตก hn และ hm ด้วย obtain สองครั้ง", "พยานคือ x * l + y * k"]
        },
        {
          id: "nt-d4", source: "slide",
          title: "หารกันและกัน ⇒ เท่ากันหรือเป็นค่าลบของกัน",
          statement: R`ถ้า $d \mid n$ และ $n \mid d$ แล้ว $d = \pm n$`,
          lean: R`theorem nt_dvd_antisymm (d n : ℤ) (h1 : d ∣ n) (h2 : n ∣ d) :
    d = n ∨ d = -n := by
  sorry`,
          solution: R`  have h : d.natAbs = n.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)
  exact Int.natAbs_eq_natAbs_iff.mp h`,
          note: "ข้อนี้ใช้ทฤษฎีบทใน Mathlib: ถ้าค่าสัมบูรณ์หารกันและกัน (เป็นจำนวนนับ) จะเท่ากัน แล้วจึงแปลงกลับเป็น d = n ∨ d = -n",
          paper: [
            R`$n = dk$ และ $d = nl$ จึงได้ $d = d(kl)$`,
            R`ถ้า $d = 0$ แล้ว $$\begin{aligned}n &= 0 \cdot k \\ &= 0 \\ &= d\end{aligned}$$`,
            R`ถ้า $d \neq 0$ หารทั้งสองข้างด้วย $d$ ได้ $kl = 1$ จำนวนเต็มที่คูณกันได้ 1 มีแค่ $k = l = 1$ หรือ $k = l = -1$`,
            R`ดังนั้น $d = n$ หรือ $d = -n$ ∎`
          ],
          hints: ["แทน n = dk ลงใน d = nl", "แยกกรณี d = 0 และ d ≠ 0", "จำนวนเต็มสองตัวที่คูณกันได้ 1 คือ?"],
          leanHints: [
            "แนวทางสั้นใน Lean: เปลี่ยนเป็นค่าสัมบูรณ์ d.natAbs (จำนวนนับ) ซึ่งการหารกันและกันทำให้เท่ากัน",
            "Int.natAbs_dvd_natAbs : a.natAbs ∣ b.natAbs ↔ a ∣ b และ Nat.dvd_antisymm : m ∣ n → n ∣ m → m = n",
            "สุดท้ายใช้ Int.natAbs_eq_natAbs_iff : a.natAbs = b.natAbs ↔ a = b ∨ a = -b",
            "ถ้าจำชื่อทฤษฎีบทไม่ได้ ลองพิมพ์ exact? ให้ Lean ค้นหาให้"
          ]
        },
        {
          id: "nt-d5", source: "extra",
          title: "หารด้วย 6 ลงตัว",
          statement: R`ถ้า $6 \mid n$ แล้ว $2 \mid n$ และ $3 \mid n$`,
          lean: R`theorem nt_six_dvd (n : ℤ) (h : 6 ∣ n) : 2 ∣ n ∧ 3 ∣ n := by
  sorry`,
          solution: R`  obtain ⟨k, hk⟩ := h
  exact ⟨⟨3 * k, by rw [hk]; ring⟩, ⟨2 * k, by rw [hk]; ring⟩⟩`,
          paper: [
            R`$n = 6k$ สำหรับจำนวนเต็ม $k$`,
            R`$n = 2(3k)$ ดังนั้น $2 \mid n$ และ $n = 3(2k)$ ดังนั้น $3 \mid n$ ∎`
          ],
          hints: ["เขียน n = 6k แล้วแยก 6 = 2 · 3"],
          leanHints: ["เป้าหมายเป็น ∧ ต้องให้บทพิสูจน์สองส่วนในรูป ⟨ส่วนแรก, ส่วนที่สอง⟩", "แต่ละส่วนเป็น ⟨พยาน, by rw [hk]; ring⟩ โดยพยานคือ 3 * k และ 2 * k"]
        },
        {
          id: "nt-d6", source: "extra",
          title: "ผลคูณของจำนวนเต็มสองจำนวนที่ติดกัน",
          statement: R`$2 \mid n(n+1)$ สำหรับทุกจำนวนเต็ม $n$`,
          lean: R`theorem nt_two_dvd_consec (n : ℤ) : 2 ∣ n * (n + 1) := by
  sorry`,
          solution: R`  rcases Int.emod_two_eq_zero_or_one n with h | h
  · exact Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h) _
  · exact Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (by omega)) _`,
          paper: [
            R`แยกกรณีตามเศษจากการหาร $n$ ด้วย 2`,
            R`กรณี $n \,\%\, 2 = 0$: $2 \mid n$ จึง $2 \mid n(n+1)$ (หารตัวหนึ่งได้ ก็หารผลคูณได้)`,
            R`กรณี $n \,\%\, 2 = 1$: $(n+1) \,\%\, 2 = 0$ จึง $2 \mid (n+1)$ และ $2 \mid n(n+1)$ ∎`
          ],
          hints: ["ใช้การพิสูจน์แบบแยกกรณีจากบทที่ 3: n เป็นจำนวนคู่หรือคี่", "ในแต่ละกรณี มีตัวประกอบหนึ่งตัวที่หารด้วย 2 ลงตัว"],
          leanHints: [
            "rcases Int.emod_two_eq_zero_or_one n with h | h แยกเป็น n % 2 = 0 หรือ n % 2 = 1",
            "Int.dvd_of_emod_eq_zero : n % d = 0 → d ∣ n",
            "Dvd.dvd.mul_right : a ∣ b → ∀ c, a ∣ b * c และ Dvd.dvd.mul_left : a ∣ b → ∀ c, a ∣ c * b",
            "กรณีที่สองต้องพิสูจน์ (n + 1) % 2 = 0 จาก h — ใช้ (by omega)"
          ]
        }
      ]
    },

    // ───────────────────────────── PRIMES ─────────────────────────────
    {
      id: "primes",
      name: "Prime & Factorization",
      th: "จำนวนเฉพาะและการแยกตัวประกอบ",
      idea: "จำนวนเฉพาะคือจำนวนเต็ม p > 1 ที่มีตัวหารบวกเพียง 1 กับตัวมันเอง ส่วนจำนวนเต็ม n > 1 ที่ไม่ใช่จำนวนเฉพาะเรียกว่าจำนวนประกอบ (composite) จำนวนเต็มบวกทุกตัวที่มากกว่า 1 แยกตัวประกอบเป็นผลคูณของจำนวนเฉพาะได้แบบเดียว",
      form: R`$$a = p_1^{x_1} \, p_2^{x_2} \cdots p_t^{x_t}, \qquad p_1 < p_2 < \cdots < p_t \text{ เป็นจำนวนเฉพาะ (Unique Factorization)}$$`,
      leanPattern: "Nat.Prime p · norm_num ตรวจว่าเป็นจำนวนเฉพาะ · exact ⟨พยาน, …, by norm_num⟩",
      example: {
        title: "ตัวอย่าง: จำนวนเฉพาะมีไม่สิ้นสุด (Euclid)",
        statement: R`สำหรับทุกจำนวนนับ $n$ มีจำนวนเฉพาะ $p$ ที่ $p > n$`,
        paper: [
          R`พิจารณา $$\begin{aligned}N &= n! + 1 \\ &> 1\end{aligned}$$ ให้ $p$ เป็นตัวประกอบเฉพาะที่เล็กที่สุดของ $N$`,
          R`สมมติ (เพื่อหาข้อขัดแย้ง) ว่า $p \le n$ จะได้ $p \mid n!$ เพราะ $n! = 1 \cdot 2 \cdots n$ มี $p$ เป็นตัวคูณ`,
          R`$p \mid n! + 1$ และ $p \mid n!$ ดังนั้น $p \mid 1$ ซึ่งเป็นไปไม่ได้เพราะ $p > 1$`,
          R`ดังนั้น $p > n$ ∎`
        ],
        lean: R`theorem nt_exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  -- N = n! + 1 ≠ 1 จึงมีตัวประกอบเฉพาะที่เล็กที่สุด minFac N
  have hne : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : (Nat.minFac (n.factorial + 1)).Prime := Nat.minFac_prime hne
  refine ⟨Nat.minFac (n.factorial + 1), ?_, hp⟩
  -- เหลือพิสูจน์ n < p โดยข้อขัดแย้ง
  by_contra h
  push Not at h   -- h : p ≤ n
  have h1 : Nat.minFac (n.factorial + 1) ∣ n.factorial := Nat.dvd_factorial hp.pos h
  have h2 : Nat.minFac (n.factorial + 1) ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : Nat.minFac (n.factorial + 1) ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)`
      },
      exercises: [
        {
          id: "nt-p1", source: "slide",
          title: "แยกตัวประกอบ 91",
          statement: R`91 ไม่เป็นจำนวนเฉพาะ: จงหาจำนวนเต็ม $a, b > 1$ ที่ $ab = 91$`,
          lean: R`theorem nt_91 : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = 91 := by
  sorry`,
          solution: R`  exact ⟨7, 13, by norm_num⟩`,
          paper: [R`ลองหารด้วยจำนวนเฉพาะ $2, 3, 5, 7$ ตามลำดับ: $91 = 7 \times 13$ ∎`],
          hints: ["ลองหาร 91 ด้วยจำนวนเฉพาะ 2, 3, 5, 7, … จนกว่าจะหารลงตัว", "พอถึงไหนจึงหยุดได้? ตรวจถึง √91 ≈ 9.5 ก็พอ"],
          leanHints: ["เลือกพยานสองตัวพร้อมกัน: exact ⟨a, b, by norm_num⟩", "norm_num จะตรวจ 1 < a ∧ 1 < b ∧ a * b = 91 ให้"]
        },
        {
          id: "nt-p2", source: "slide",
          title: "แยกตัวประกอบ 11011",
          statement: R`จงหาจำนวนเฉพาะ $p, q, r$ ที่ $11011 = p \cdot q^2 \cdot r$`,
          lean: R`theorem nt_11011 :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p * q ^ 2 * r = 11011 := by
  sorry`,
          solution: R`  exact ⟨7, 11, 13, by norm_num⟩`,
          paper: [
            R`$11011 = 11 \times 1001$ (ลองหารด้วย 11: $1 - 1 + 0 - 1 + 1 = 0$)`,
            R`$1001 = 7 \times 11 \times 13$ ดังนั้น $11011 = 7 \times 11^2 \times 13$ ∎`
          ],
          hints: ["ทดสอบการหารด้วย 11: ผลบวกสลับเครื่องหมายของหลัก 1−1+0−1+1", "1001 เป็นจำนวนที่คุ้นเคย: 7 × 11 × 13"],
          leanHints: ["exact ⟨p, q, r, by norm_num⟩ — norm_num ตรวจได้ทั้ง Nat.Prime และผลคูณ"]
        },
        {
          id: "nt-p3", source: "extra",
          title: "จำนวนเฉพาะที่ไม่ใช่ 2 เป็นจำนวนคี่",
          statement: R`ถ้า $p$ เป็นจำนวนเฉพาะ และ $p \neq 2$ แล้ว $p$ เป็นจำนวนคี่ ($p \,\%\, 2 = 1$)`,
          lean: R`theorem nt_prime_odd (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 := by
  sorry`,
          solution: R`  by_contra h
  have h2' : 2 ∣ p := by omega
  rcases hp.eq_one_or_self_of_dvd 2 h2' with h3 | h3 <;> omega`,
          paper: [
            R`สมมติ (เพื่อหาข้อขัดแย้ง) ว่า $p$ เป็นจำนวนคู่ จะได้ $2 \mid p$`,
            R`$p$ เป็นจำนวนเฉพาะ ตัวหารของ $p$ มีแค่ $1$ กับ $p$ ดังนั้น $2 = 1$ หรือ $2 = p$`,
            R`$2 = 1$ เป็นไปไม่ได้ และ $2 = p$ ขัดกับ $p \neq 2$ ∎`
          ],
          hints: ["ใช้การพิสูจน์โดยข้อขัดแย้ง", "จำนวนเฉพาะมีตัวหารบวกแค่ 1 กับตัวเอง แล้ว 2 เป็นตัวไหน?"],
          leanHints: [
            "by_contra h แล้วได้ 2 ∣ p จาก h ด้วย by omega",
            "hp.eq_one_or_self_of_dvd 2 h2' : 2 = 1 ∨ 2 = p",
            "แยกกรณีด้วย rcases … with h3 | h3 <;> omega (ทั้งสองกรณีขัดแย้งทางเลขคณิต)"
          ]
        },
        {
          id: "nt-p4", source: "extra",
          title: "จำนวนประกอบมีตัวหารแท้",
          statement: R`ถ้า $n \ge 2$ ไม่เป็นจำนวนเฉพาะ แล้วมี $a$ ที่ $a \mid n$ และ $2 \le a < n$`,
          lean: R`theorem nt_composite (n : ℕ) (h1 : 2 ≤ n) (hn : ¬ n.Prime) :
    ∃ a, a ∣ n ∧ 2 ≤ a ∧ a < n := by
  sorry`,
          solution: R`  exact Nat.exists_dvd_of_not_prime2 h1 hn`,
          note: "ข้อนี้ฝึกการค้นหาทฤษฎีบทใน Mathlib ด้วย exact? — ลองพิมพ์ exact? แล้วดูข้อเสนอในแผง Infoview",
          paper: [
            R`$n$ ไม่เป็นจำนวนเฉพาะ จึงมีตัวหาร $a$ ที่ไม่ใช่ $1$ และไม่ใช่ $n$`,
            R`ตัวหารบวกของ $n$ ไม่เกิน $n$ ดังนั้น $2 \le a < n$ ∎`
          ],
          hints: ["นี่คือนิยามของจำนวนประกอบนั่นเอง"],
          leanHints: ["พิมพ์ exact? แทน sorry แล้วรอสักครู่ Lean จะเสนอทฤษฎีบทที่ตรงกับเป้าหมาย", "ทฤษฎีบทที่ต้องการชื่อ Nat.exists_dvd_of_not_prime2"]
        }
      ]
    },

    // ───────────────────────────── GCD ─────────────────────────────
    {
      id: "gcd",
      name: "Greatest Common Divisor",
      th: "ตัวหารร่วมมาก (ห.ร.ม.)",
      idea: "GCD(a, b) คือจำนวนที่มากที่สุดที่หารทั้ง a และ b ลงตัว ถ้า GCD(a, b) = 1 เรียกว่า a และ b เป็นจำนวนเฉพาะสัมพัทธ์ (relatively prime) หาได้สองวิธี: แยกตัวประกอบแล้วเลือกเลขชี้กำลังที่น้อยกว่าของจำนวนเฉพาะแต่ละตัว หรือใช้ขั้นตอนวิธีของยุคลิด (Euclidean Algorithm) ซึ่งไม่ต้องแยกตัวประกอบและเร็วกว่า",
      form: R`$$\gcd(a, b) = \gcd(b \bmod a,\; a), \qquad \gcd(0, b) = b$$`,
      leanPattern: "Nat.gcd a b · calc + rw [Nat.gcd_rec] ทีละขั้นแบบยุคลิด · Nat.gcd_dvd_left / Nat.gcd_dvd_right / Nat.dvd_gcd",
      example: {
        title: "ตัวอย่างจากสไลด์: gcd(482, 1180) ด้วยขั้นตอนวิธีของยุคลิด",
        statement: R`จงหา $\gcd(482, 1180)$`,
        paper: [
          R`$1180 = 2 \cdot 482 + 216$`,
          R`$482 = 2 \cdot 216 + 50$`,
          R`$216 = 4 \cdot 50 + 16$`,
          R`$50 = 3 \cdot 16 + 2$`,
          R`$16 = 8 \cdot 2 + 0$ — เศษที่ไม่เป็นศูนย์ตัวสุดท้ายคือ $2$ ดังนั้น $\gcd(482, 1180) = 2$ ∎`
        ],
        lean: R`theorem nt_gcd_482_1180 : Nat.gcd 482 1180 = 2 := by
  -- Nat.gcd_rec : gcd m n = gcd (n % m) m  (หนึ่งขั้นของยุคลิด)
  calc Nat.gcd 482 1180
      = Nat.gcd 216 482 := by rw [Nat.gcd_rec]   -- 1180 = 2·482 + 216
    _ = Nat.gcd 50 216 := by rw [Nat.gcd_rec]    -- 482 = 2·216 + 50
    _ = Nat.gcd 16 50 := by rw [Nat.gcd_rec]     -- 216 = 4·50 + 16
    _ = Nat.gcd 2 16 := by rw [Nat.gcd_rec]      -- 50 = 3·16 + 2
    _ = Nat.gcd 0 2 := by rw [Nat.gcd_rec]       -- 16 = 8·2 + 0
    _ = 2 := Nat.gcd_zero_left 2`
      },
      exercises: [
        {
          id: "nt-g1", source: "slide",
          title: "GCD ด้วยการแยกตัวประกอบ",
          statement: R`แยกตัวประกอบ $576$ และ $135$ แล้วหา $\gcd(576, 135)$`,
          lean: R`theorem nt_gcd_576_135 :
    576 = 2 ^ 6 * 3 ^ 2 ∧ 135 = 3 ^ 3 * 5 ∧ Nat.gcd 576 135 = 3 ^ 2 := by
  sorry`,
          solution: R`  norm_num`,
          note: "norm_num คำนวณ Nat.gcd ของตัวเลขได้โดยตรง แต่ควรตรวจคำตอบบนกระดาษด้วยการแยกตัวประกอบก่อน",
          paper: [
            R`$576 = 2^6 \cdot 3^2$ และ $135 = 3^3 \cdot 5$`,
            R`จำนวนเฉพาะที่มีร่วมกันคือ 3 เลือกเลขชี้กำลังที่น้อยกว่า: $\min(2, 3) = 2$`,
            R`2 และ 5 ไม่ได้อยู่ทั้งสองจำนวน จึงไม่อยู่ใน gcd ดังนั้น $$\begin{aligned}\gcd &= 3^2 \\ &= 9\end{aligned}$$ ∎`
          ],
          hints: ["แยกตัวประกอบแต่ละจำนวนก่อน", "gcd ใช้เฉพาะจำนวนเฉพาะที่มีร่วมกัน ด้วยเลขชี้กำลังที่น้อยกว่า"],
          leanHints: ["ทุกส่วนของโจทย์เป็นการคำนวณตัวเลข — ลอง norm_num"]
        },
        {
          id: "nt-g2", source: "extra",
          title: "ขั้นตอนวิธีของยุคลิด: gcd(198, 252)",
          statement: R`ใช้ขั้นตอนวิธีของยุคลิดหา $\gcd(198, 252)$ และเขียนแต่ละขั้นใน Lean`,
          lean: R`theorem nt_gcd_198_252 : Nat.gcd 198 252 = 18 := by
  sorry`,
          solution: R`  calc Nat.gcd 198 252
      = Nat.gcd 54 198 := by rw [Nat.gcd_rec]   -- 252 = 1·198 + 54
    _ = Nat.gcd 36 54 := by rw [Nat.gcd_rec]    -- 198 = 3·54 + 36
    _ = Nat.gcd 18 36 := by rw [Nat.gcd_rec]    -- 54 = 1·36 + 18
    _ = Nat.gcd 0 18 := by rw [Nat.gcd_rec]     -- 36 = 2·18 + 0
    _ = 18 := Nat.gcd_zero_left 18`,
          note: "norm_num หรือ decide ปิดข้อนี้ได้ในบรรทัดเดียว แต่โจทย์ต้องการให้เขียนแต่ละขั้นของยุคลิดด้วย calc",
          paper: [
            R`$252 = 1 \cdot 198 + 54$`,
            R`$198 = 3 \cdot 54 + 36$`,
            R`$54 = 1 \cdot 36 + 18$`,
            R`$36 = 2 \cdot 18 + 0$ ดังนั้น $\gcd(198, 252) = 18$ ∎`
          ],
          hints: ["หารจำนวนที่ใหญ่กว่าด้วยจำนวนที่เล็กกว่า เก็บเศษไว้", "ทำซ้ำกับ (ตัวหาร, เศษ) จนเศษเป็น 0"],
          leanHints: [
            "ดูรูปแบบจากตัวอย่าง gcd(482, 1180) ด้านบน",
            "แต่ละบรรทัดของ calc คือ Nat.gcd (เศษ) (ตัวหาร) และพิสูจน์ด้วย by rw [Nat.gcd_rec]",
            "บรรทัดสุดท้าย: _ = 18 := Nat.gcd_zero_left 18"
          ]
        },
        {
          id: "nt-g3", source: "extra",
          title: "ตัวหารร่วมหาร gcd ลงตัว",
          statement: R`ถ้า $d \mid a$ และ $d \mid b$ แล้ว $d \mid \gcd(a, b)$`,
          lean: R`theorem nt_dvd_gcd (a b d : ℕ) (ha : d ∣ a) (hb : d ∣ b) : d ∣ Nat.gcd a b := by
  sorry`,
          solution: R`  exact Nat.dvd_gcd ha hb`,
          paper: [
            R`ขั้นตอนวิธีของยุคลิดสร้างเศษแต่ละตัวเป็น $r = b - qa$ ซึ่ง $d$ หารลงตัว (ผลรวมเชิงเส้น)`,
            R`ทุกเศษในขั้นตอนจึงหารด้วย $d$ ลงตัว รวมถึงเศษที่ไม่เป็นศูนย์ตัวสุดท้ายซึ่งคือ $\gcd(a, b)$ ∎`
          ],
          hints: ["นึกถึงสมบัติ d ∣ n ∧ d ∣ m → d ∣ (xm + yn)", "เศษแต่ละขั้นของยุคลิดเป็นผลรวมเชิงเส้นของสองจำนวนก่อนหน้า"],
          leanHints: ["นี่คือสมบัติพื้นฐานของ gcd ใน Mathlib — ลอง exact?", "ทฤษฎีบทชื่อ Nat.dvd_gcd"]
        },
        {
          id: "nt-g4", source: "extra",
          title: "gcd หารผลรวมเชิงเส้นลงตัว",
          statement: R`$\gcd(a, b) \mid ax + by$ สำหรับทุกจำนวนนับ $x, y$`,
          lean: R`theorem nt_gcd_dvd_lin (a b x y : ℕ) : Nat.gcd a b ∣ a * x + b * y := by
  sorry`,
          solution: R`  have ha : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  exact dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)`,
          paper: [
            R`ให้ $g = \gcd(a, b)$ จะได้ $g \mid a$ และ $g \mid b$`,
            R`ใช้สมบัติ $d \mid n \land d \mid m \Rightarrow d \mid (xm + yn)$ ได้ $g \mid ax + by$ ∎`
          ],
          hints: ["gcd หารทั้ง a และ b ลงตัว", "จากนั้นใช้สมบัติผลรวมเชิงเส้นของการหารลงตัว"],
          leanHints: [
            "Nat.gcd_dvd_left a b : gcd a b ∣ a และ Nat.gcd_dvd_right a b : gcd a b ∣ b",
            "dvd_mul_of_dvd_left : a ∣ b → ∀ c, a ∣ b * c และ dvd_add : a ∣ b → a ∣ c → a ∣ b + c",
            "ระวัง: ถ้า obtain ⟨k, hk⟩ แล้ว rw [hk] จะไปแทน a ข้างใน Nat.gcd a b ด้วย — ใช้ทฤษฎีบทข้างบนแทน"
          ]
        },
        {
          id: "nt-g5", source: "extra",
          title: "จำนวนที่ติดกันเป็นจำนวนเฉพาะสัมพัทธ์",
          statement: R`$\gcd(n, n + 1) = 1$ สำหรับทุกจำนวนนับ $n$`,
          lean: R`theorem nt_coprime_succ (n : ℕ) : Nat.gcd n (n + 1) = 1 := by
  sorry`,
          solution: R`  have h1 : Nat.gcd n (n + 1) ∣ n := Nat.gcd_dvd_left n (n + 1)
  have h2 : Nat.gcd n (n + 1) ∣ n + 1 := Nat.gcd_dvd_right n (n + 1)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)`,
          paper: [
            R`ให้ $g = \gcd(n, n+1)$ จะได้ $g \mid n$ และ $g \mid n + 1$`,
            R`ดังนั้น $g \mid (n + 1) - n = 1$ จึงได้ $g = 1$ ∎`
          ],
          hints: ["gcd หารทั้งสองจำนวนลงตัว จึงหารผลต่างลงตัวด้วย", "จำนวนนับที่หาร 1 ลงตัวมีตัวเดียว"],
          leanHints: [
            "เริ่มจาก have h1 : … ∣ n := Nat.gcd_dvd_left … และ have h2 : … ∣ n + 1 := Nat.gcd_dvd_right …",
            "Nat.dvd_add_right h1 : g ∣ n + m ↔ g ∣ m ใช้ .mp h2 ได้ g ∣ 1",
            "Nat.dvd_one : g ∣ 1 ↔ g = 1"
          ]
        }
      ]
    },

    // ───────────────────────────── MODULAR ─────────────────────────────
    {
      id: "modular",
      name: "Modular Arithmetic",
      th: "เลขคณิตมอดุลาร์",
      idea: "a mod n คือเศษจากการหาร a ด้วย n (เช่น 8 mod 3 = 2) และ a สมภาค (congruent) กับ b มอดุโล n เมื่อเศษเท่ากัน ซึ่งเหมือนกับ n หาร a − b ลงตัว การบวก ลบ และคูณ ทำกับเศษก่อนแล้วค่อย mod ได้",
      form: R`$$a \equiv b \pmod n \iff a \bmod n = b \bmod n \iff n \mid (a - b)$$
$$[(a \bmod n) + (b \bmod n)] \bmod n = (a + b) \bmod n, \qquad [(a \bmod n)(b \bmod n)] \bmod n = ab \bmod n$$`,
      warn: R`ใน Lean <code>%</code> ของจำนวนเต็มให้เศษที่ไม่เป็นลบเสมอเมื่อ $n \neq 0$ เช่น <code>-11 % 8 = 5</code> และเขียนการสมภาคเป็น <code>a ≡ b [ZMOD n]</code> (พิมพ์ <code>\equiv</code>) ซึ่งนิยามว่า <code>a % n = b % n</code> — เปิดนิยามด้วย <code>unfold Int.ModEq</code>`,
      leanPattern: "unfold Int.ModEq at h ⊢ → rw [Int.add_emod / Int.mul_emod / Int.sub_emod, h, …]",
      example: {
        title: "ตัวอย่างจากสไลด์: a ≡ b (mod n) ⇒ n ∣ (a − b)",
        statement: R`ถ้า $a \equiv b \pmod n$ แล้ว $n \mid (a - b)$`,
        paper: [
          R`$a \equiv b \pmod n$ แปลว่า $a \bmod n = b \bmod n = r$`,
          R`เขียน $a = nq_1 + r$ และ $b = nq_2 + r$`,
          R`$a - b = n(q_1 - q_2)$ ดังนั้น $n \mid (a - b)$ ∎`
        ],
        lean: R`theorem nt_dvd_sub_of_modEq (a b n : ℤ) (h : a ≡ b [ZMOD n]) : n ∣ a - b := by
  unfold Int.ModEq at h            -- h : a % n = b % n
  apply Int.dvd_of_emod_eq_zero    -- เป้าหมาย: (a - b) % n = 0
  -- (a - b) % n = (a % n - b % n) % n = (b % n - b % n) % n = 0 % n = 0
  rw [Int.sub_emod, h, sub_self, Int.zero_emod]`
      },
      exercises: [
        {
          id: "nt-m1", source: "slide",
          title: "ตรวจการสมภาค",
          statement: R`จริงหรือไม่: $32 \equiv 7 \pmod 5$, $\;23 \equiv 8 \pmod 5$, $\;-11 \equiv 5 \pmod 8$`,
          lean: R`theorem nt_modEq_examples :
    32 ≡ 7 [ZMOD 5] ∧ 23 ≡ 8 [ZMOD 5] ∧ -11 ≡ 5 [ZMOD 8] := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`$32 \bmod 5 = 2$ และ $7 \bmod 5 = 2$ จริง (หรือ $$\begin{aligned}32 - 7 &= 25 \\ &= 5 \cdot 5\end{aligned}$$)`,
            R`$23 \bmod 5 = 3$ และ $8 \bmod 5 = 3$ จริง ($23 - 8 = 15$)`,
            R`$-11 = 8 \cdot (-2) + 5$ จึง $-11 \bmod 8 = 5$ จริง ($-11 - 5 = -16$) ∎`
          ],
          hints: ["ตรวจว่า n หารผลต่างลงตัวหรือไม่ — ง่ายกว่าหาเศษ", "เศษของจำนวนลบ: −11 = 8 · (−2) + 5"],
          leanHints: ["ข้อความที่คำนวณได้ด้วยตัวเลขล้วน ใช้ decide ให้ Lean คำนวณและตรวจ"]
        },
        {
          id: "nt-m2", source: "slide",
          title: "n ∣ (a − b) ⇒ a ≡ b (mod n)",
          statement: R`ถ้า $n \mid (a - b)$ แล้ว $a \equiv b \pmod n$ (บทกลับของตัวอย่าง)`,
          lean: R`theorem nt_modEq_of_dvd (a b n : ℤ) (h : n ∣ a - b) : a ≡ b [ZMOD n] := by
  sorry`,
          solution: R`  unfold Int.ModEq
  obtain ⟨k, hk⟩ := h
  have ha : a = b + n * k := by linarith
  rw [ha, Int.add_mul_emod_self_left]`,
          paper: [
            R`$a - b = nk$ จึง $a = b + nk$`,
            R`การบวกพหุคูณของ $n$ ไม่เปลี่ยนเศษ: $(b + nk) \bmod n = b \bmod n$ ∎`
          ],
          hints: ["เขียน a ในรูป b + (พหุคูณของ n)", "บวกพหุคูณของ n แล้วเศษไม่เปลี่ยน"],
          leanHints: [
            "unfold Int.ModEq เปลี่ยนเป้าหมายเป็น a % n = b % n",
            "obtain ⟨k, hk⟩ := h แล้ว have ha : a = b + n * k := by linarith",
            "Int.add_mul_emod_self_left : (a + b * c) % b = a % b"
          ]
        },
        {
          id: "nt-m3", source: "slide",
          title: "สมบัติสมมาตร",
          statement: R`ถ้า $a \equiv b \pmod n$ แล้ว $b \equiv a \pmod n$`,
          lean: R`theorem nt_modEq_symm (a b n : ℤ) (h : a ≡ b [ZMOD n]) : b ≡ a [ZMOD n] := by
  sorry`,
          solution: R`  unfold Int.ModEq at h ⊢
  exact h.symm`,
          paper: [R`$a \bmod n = b \bmod n$ ดังนั้น $b \bmod n = a \bmod n$ (การเท่ากันสมมาตร) ∎`],
          hints: ["เปิดนิยามแล้วจะเห็นว่าเป็นแค่การสลับข้างของสมการ"],
          leanHints: ["unfold Int.ModEq at h ⊢ เปิดนิยามทั้งใน h และเป้าหมาย", "h.symm สลับข้างของสมการ h"]
        },
        {
          id: "nt-m4", source: "slide",
          title: "สมบัติถ่ายทอด",
          statement: R`ถ้า $a \equiv b \pmod n$ และ $b \equiv c \pmod n$ แล้ว $a \equiv c \pmod n$`,
          lean: R`theorem nt_modEq_trans (a b c n : ℤ) (h1 : a ≡ b [ZMOD n]) (h2 : b ≡ c [ZMOD n]) :
    a ≡ c [ZMOD n] := by
  sorry`,
          solution: R`  unfold Int.ModEq at h1 h2 ⊢
  rw [h1, h2]`,
          paper: [R`$a \bmod n = b \bmod n = c \bmod n$ ∎`],
          hints: ["ต่อสมการสองอันเข้าด้วยกัน"],
          leanHints: ["unfold Int.ModEq at h1 h2 ⊢", "rw [h1, h2] แทน a % n ด้วย b % n แล้วด้วย c % n"]
        },
        {
          id: "nt-m5", source: "slide",
          title: "บวกการสมภาค",
          statement: R`ถ้า $a \equiv b \pmod n$ และ $c \equiv d \pmod n$ แล้ว $a + c \equiv b + d \pmod n$`,
          lean: R`theorem nt_modEq_add (a b c d n : ℤ) (h1 : a ≡ b [ZMOD n]) (h2 : c ≡ d [ZMOD n]) :
    a + c ≡ b + d [ZMOD n] := by
  sorry`,
          solution: R`  unfold Int.ModEq at h1 h2 ⊢
  rw [Int.add_emod, h1, h2, ← Int.add_emod]`,
          paper: [
            R`$(a + c) \bmod n = [(a \bmod n) + (c \bmod n)] \bmod n$`,
            R`$$\begin{aligned} &= [(b \bmod n) + (d \bmod n)] \bmod n \\ &= (b + d) \bmod n\end{aligned}$$ ∎`
          ],
          hints: ["ใช้สมบัติ [(a mod n) + (b mod n)] mod n = (a + b) mod n", "แทน a mod n และ c mod n ตามสมมติฐาน แล้วใช้สมบัติเดิมย้อนกลับ"],
          leanHints: [
            "Int.add_emod : (a + b) % n = (a % n + b % n) % n",
            "rw [Int.add_emod, h1, h2] แล้วใช้ ← Int.add_emod เพื่อรวมกลับเป็น (b + d) % n"
          ]
        },
        {
          id: "nt-m6", source: "slide",
          title: "คูณการสมภาค",
          statement: R`ถ้า $a \equiv b \pmod n$ และ $c \equiv d \pmod n$ แล้ว $ac \equiv bd \pmod n$`,
          lean: R`theorem nt_modEq_mul (a b c d n : ℤ) (h1 : a ≡ b [ZMOD n]) (h2 : c ≡ d [ZMOD n]) :
    a * c ≡ b * d [ZMOD n] := by
  sorry`,
          solution: R`  unfold Int.ModEq at h1 h2 ⊢
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]`,
          paper: [
            R`$ac \bmod n = [(a \bmod n)(c \bmod n)] \bmod n$`,
            R`$$\begin{aligned} &= [(b \bmod n)(d \bmod n)] \bmod n \\ &= bd \bmod n\end{aligned}$$ ∎`
          ],
          hints: ["เหมือนข้อบวก แต่ใช้สมบัติของการคูณ"],
          leanHints: ["Int.mul_emod : (a * b) % n = (a % n) * (b % n) % n", "รูปแบบเดียวกับข้อบวก: rw [Int.mul_emod, h1, h2, ← Int.mul_emod]"]
        },
        {
          id: "nt-m7", source: "extra",
          title: "กำลังสองมอดุโล 4",
          statement: R`สำหรับทุกจำนวนเต็ม $n$: $n^2 \bmod 4$ เป็น $0$ หรือ $1$ เท่านั้น`,
          lean: R`theorem nt_sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  sorry`,
          solution: R`  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [pow_two, Int.mul_emod, h]`,
          paper: [
            R`$n^2 \bmod 4 = [(n \bmod 4)(n \bmod 4)] \bmod 4$ จึงตรวจแค่ $n \bmod 4 \in \{0, 1, 2, 3\}$`,
            R`$0^2 = 0$, $1^2 = 1$, $$\begin{aligned}2^2 &= 4 \\ &\equiv 0\end{aligned}$$, $$\begin{aligned}3^2 &= 9 \\ &\equiv 1 \pmod 4\end{aligned}$$ ∎`
          ],
          hints: ["ใช้สมบัติการคูณของ mod: n² mod 4 ขึ้นกับ n mod 4 เท่านั้น", "แยกกรณีตามเศษ 4 แบบ"],
          leanHints: [
            "แยกกรณี: rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h",
            "ต่อด้วย <;> เพื่อใช้ tactic เดียวกับทุกกรณี: simp [pow_two, Int.mul_emod, h]"
          ]
        },
        {
          id: "nt-m8", source: "extra",
          title: "หลักหน่วยของ 7¹⁰⁰",
          statement: R`จงแสดงว่า $7^{100} \equiv 1 \pmod{10}$ (หลักหน่วยของ $7^{100}$ คือ 1)`,
          lean: R`theorem nt_seven_pow : (7 : ℤ) ^ 100 ≡ 1 [ZMOD 10] := by
  sorry`,
          solution: R`  have h : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 10] := by decide
  have h25 := h.pow 25
  rw [one_pow, ← pow_mul] at h25
  exact h25`,
          note: "decide หรือ norm_num [Int.ModEq] คำนวณ 7^100 ตรง ๆ ก็ได้ แต่แนวคิดบนกระดาษคือหารอบของหลักหน่วย",
          paper: [
            R`$7^1 = 7,\; 7^2 = 49,\; 7^3 \equiv 3,\; 7^4 = 2401 \equiv 1 \pmod{10}$`,
            R`$$\begin{aligned}7^{100} &= (7^4)^{25} \\ &\equiv 1^{25} \\ &= 1 \pmod{10}\end{aligned}$$ ∎`
          ],
          hints: ["ดูหลักหน่วยของ 7, 7², 7³, 7⁴, … เป็นรอบ", "ยกกำลังทั้งสองข้างของการสมภาคได้ (มาจากสมบัติการคูณ)"],
          leanHints: [
            "เริ่มจาก have h : (7 : ℤ) ^ 4 ≡ 1 [ZMOD 10] := by decide",
            "h.pow 25 : (7 ^ 4) ^ 25 ≡ 1 ^ 25 [ZMOD 10]",
            "จัดรูปด้วย rw [one_pow, ← pow_mul] at h25 แล้ว exact h25"
          ]
        }
      ]
    }
  ];

  const warmup = {
    id: "nt-w1", source: "extra",
    title: "อุ่นเครื่อง: 7 หาร 91 ลงตัว",
    statement: R`จงแสดงว่า $7 \mid 91$`,
    lean: R`theorem nt_warm : (7 : ℤ) ∣ 91 := by
  sorry`,
    solution: R`  exact ⟨13, by norm_num⟩`,
    paper: [R`$91 = 7 \times 13$ และ $13$ เป็นจำนวนเต็ม ดังนั้น $7 \mid 91$ ∎`],
    hints: ["7 ∣ 91 แปลว่า 91 = 7 × (จำนวนเต็มบางตัว)"],
    leanHints: ["เป้าหมายคือ ∃ k, 91 = 7 * k — เลือกพยานด้วย exact ⟨k, by norm_num⟩"]
  };

  // แบบทดสอบท้ายบท: แต่ละข้อมีตัวเลือกของตัวเอง (answer = ลำดับตัวเลือกที่ถูก เริ่มจาก 0)
  const quiz = [
    { q: R`$\gcd(482, 1180) = \;?$`, options: ["1", "2", "4", "6"], answer: 1,
      why: R`ยุคลิด: $1180 \to 216 \to 50 \to 16 \to 2 \to 0$ เศษที่ไม่เป็นศูนย์ตัวสุดท้ายคือ 2` },
    { q: R`$\gcd(576, 135)$ เมื่อ $576 = 2^6 \cdot 3^2$ และ $135 = 3^3 \cdot 5$`, options: ["3", "9", "27", "45"], answer: 1,
      why: R`มีจำนวนเฉพาะร่วมกันแค่ 3 เลือกเลขชี้กำลังที่น้อยกว่า: $3^{\min(2,3)} = 9$` },
    { q: R`การแยกตัวประกอบของ $91$ คือ`, options: ["91 เป็นจำนวนเฉพาะ", "7 × 13", "3 × 31", "7 × 11"], answer: 1,
      why: R`$7 \times 13 = 91$ (ส่วน $3 \times 31 = 93$, $7 \times 11 = 77$)` },
    { q: R`การแยกตัวประกอบของ $11011$ คือ`, options: ["7 × 11 × 13", "7 × 11² × 13", "7² × 11 × 13", "11 × 1001"], answer: 1,
      why: R`$$\begin{aligned}11011 &= 11 \times 1001 \\ &= 11 \times 7 \times 11 \times 13 \\ &= 7 \times 11^2 \times 13\end{aligned}$$ (ตัวเลือก 11 × 1001 ยังไม่แยกจนเป็นจำนวนเฉพาะ)` },
    { q: R`$-11 \bmod 8 = \;?$`, options: ["−3", "3", "5", "11"], answer: 2,
      why: R`$-11 = 8 \cdot (-2) + 5$ โดยเศษต้องอยู่ในช่วง $0 \le r < 8$` },
    { q: R`$(17 \times 23) \bmod 5 = \;?$`, options: ["1", "2", "3", "4"], answer: 0,
      why: R`$17 \equiv 2$ และ $23 \equiv 3 \pmod 5$ จึงได้ $$\begin{aligned}2 \times 3 &= 6 \\ &\equiv 1 \pmod 5\end{aligned}$$` },
    { q: R`จำนวนใดสมภาคกับ $26$ มอดุโล $7$`, options: ["−2", "3", "4", "6"], answer: 0,
      why: R`$$\begin{aligned}26 - (-2) &= 28 \\ &= 7 \times 4\end{aligned}$$ ดังนั้น $26 \equiv -2 \pmod 7$` },
    { q: R`ถ้า $\gcd(a, b) = 1$ เรียก $a$ และ $b$ ว่า`, options: ["จำนวนเฉพาะ", "จำนวนประกอบ", "จำนวนเฉพาะสัมพัทธ์ (relatively prime)", "สมภาคกัน"], answer: 2,
      why: R`เช่น $\gcd(8, 15) = 1$ แม้ทั้ง 8 และ 15 ไม่เป็นจำนวนเฉพาะ` },
    { q: R`หลักหน่วยของ $3^{20}$ คือ`, options: ["1", "3", "7", "9"], answer: 0,
      why: R`$$\begin{aligned}3^4 &= 81 \\ &\equiv 1 \pmod{10}\end{aligned}$$ ดังนั้น $$\begin{aligned}3^{20} &= (3^4)^5 \\ &\equiv 1\end{aligned}$$` }
  ];

  const defs = [
    { term: "การหารลงตัว", def: R`$a \mid b$ เมื่อมีจำนวนเต็ม $k$ ที่ $b = ak$ — ใน Lean: <code>a ∣ b</code> (พิมพ์ <code>\mid</code>)` },
    { term: "จำนวนเฉพาะ (prime)", def: R`$p > 1$ ที่ตัวหารบวกมีแค่ $1$ กับ $p$ — ใน Lean: <code>Nat.Prime p</code> หรือ <code>p.Prime</code>` },
    { term: "จำนวนประกอบ (composite)", def: R`$n > 1$ ที่ไม่เป็นจำนวนเฉพาะ` },
    { term: "ห.ร.ม. (GCD)", def: R`จำนวนมากที่สุดที่หารทั้ง $a$ และ $b$ ลงตัว — ใน Lean: <code>Nat.gcd a b</code>` },
    { term: "จำนวนเฉพาะสัมพัทธ์", def: R`$\gcd(a, b) = 1$` },
    { term: "mod", def: R`$a \bmod n$ คือเศษจากการหาร $a$ ด้วย $n$ — ใน Lean: <code>a % n</code>` },
    { term: "การสมภาค (congruence)", def: R`$a \equiv b \pmod n \iff a \bmod n = b \bmod n$ — ใน Lean: <code>a ≡ b [ZMOD n]</code>` }
  ];

  const tactics = [
    ["obtain ⟨k, hk⟩ := h", "แตก h : a ∣ b เป็น k และ hk : b = a * k", "“จะได้ b = ak สำหรับจำนวนเต็ม k”"],
    ["exact ⟨k, by rw [hk]; ring⟩", "พิสูจน์ a ∣ b โดยเลือกพยาน k แล้วจัดรูป", "“เลือก k = …”"],
    ["norm_num", "คำนวณตัวเลข ตรวจ Nat.Prime 13, Nat.gcd 576 135 = 9", "คำนวณ"],
    ["decide", "ให้ Lean คำนวณข้อความที่ตรวจได้ด้วยตัวเลข เช่น 32 ≡ 7 [ZMOD 5]", "ตรวจด้วยการคำนวณ"],
    ["unfold Int.ModEq at h ⊢", "เปิดนิยาม a ≡ b [ZMOD n] เป็น a % n = b % n", "ใช้นิยาม"],
    ["rw [Int.add_emod]", "(a + b) % n = (a % n + b % n) % n (มี Int.mul_emod, Int.sub_emod ด้วย)", "สมบัติของ mod"],
    ["calc a = b := by …\n  _ = c := by …", "เขียนการคำนวณเป็นลำดับขั้น แต่ละขั้นมีเหตุผลของตัวเอง", "เขียนเป็นลำดับขั้น"],
    ["have h : P := by …", "พิสูจน์ข้อความย่อย P แล้วเก็บเป็น h ไว้ใช้ต่อ", "“จะได้ว่า …”"],
    ["rcases h with h1 | h2 <;> omega", "แยกกรณีแล้วใช้ tactic เดียวกันกับทุกกรณี", "แยกกรณี"],
    ["omega", "ปิดเป้าหมายเลขจำนวนเต็มเชิงเส้น รวม % และ ∣ ด้วยค่าคงที่", "เลขคณิตจำนวนเต็ม"],
    ["exact?", "ให้ Lean ค้นหาทฤษฎีบทใน Mathlib ที่ปิดเป้าหมายได้", "อ้างทฤษฎีบทที่รู้แล้ว"]
  ];

  const symbols = [
    ["\\mid", "∣"], ["\\equiv", "≡"], ["\\and", "∧"], ["\\or", "∨"], ["\\neg", "¬"], ["\\ex", "∃"],
    ["\\le", "≤"], ["\\ne", "≠"], ["\\<", "⟨"], ["\\>", "⟩"], ["\\Z", "ℤ"], ["\\N", "ℕ"], ["\\l", "←"], ["\\|-", "⊢"]
  ];

  window.CHAPTER_DATA.number = {
    id: "number", no: 4, title: "Number Theory",
    sections, quiz, defs, tactics, warmup,
    quizTitle: "คำนวณทฤษฎีจำนวน",
    quizSubtitle: "ทบทวนการหา gcd การแยกตัวประกอบ และ mod",
    intro: {
      title: "Lean สำหรับทฤษฎีจำนวน",
      subtitle: "การหารลงตัว จำนวนเฉพาะ gcd และการสมภาคใน Lean 4",
      lead: R`ถ้ายังไม่เคยใช้ Lean ให้เริ่มที่หน้า <a href="proofs.html#lean">เริ่มต้นกับ Lean ของบทที่ 3</a> ก่อน บทนี้ใช้คำสั่งเดิมเกือบทั้งหมด และเพิ่มการคำนวณตัวเลขกับ mod`,
      symbols,
      tacticsTitle: "คำสั่ง (tactic) ที่ใช้บ่อยในบทนี้",
      after: R`<p><b>ℕ หรือ ℤ?</b> โจทย์เรื่องจำนวนเฉพาะและ gcd ใช้จำนวนนับ <code>ℕ</code> ส่วนการหารลงตัวและ mod ใช้จำนวนเต็ม <code>ℤ</code> เพราะต้องมีจำนวนลบ ระวังว่าใน <code>ℕ</code> การลบติดที่ 0 เช่น <code>3 - 5 = 0</code></p>`
    }
  };
})();
