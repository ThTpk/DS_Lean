// ข้อมูลแบบฝึกหัดบท "Propositional Logic and Logic Inference" (เขียนบทพิสูจน์ด้วย Lean 4)
// โครงสร้างข้อมูลเหมือนบทที่ 3 (ดูคำอธิบายฟิลด์ใน proofs-data.js)
(function () {
  const R = String.raw;

  const sections = [
    // ───────────────────────────── TRUTH TABLES ─────────────────────────────
    {
      id: "truth",
      name: "Truth Tables",
      th: "ตารางค่าความจริง",
      idea: "ประพจน์เชิงซ้อนสร้างจากประพจน์เชิงเดี่ยวด้วยตัวเชื่อม ∧ ∨ ¬ → ↔ ตารางค่าความจริงไล่ทุกกรณีของตัวแปร (n ตัวแปรมี 2ⁿ แถว) แล้วจำแนกประพจน์เป็น tautology (จริงทุกแถว) self-contradiction (เท็จทุกแถว) หรือ contingent (มีทั้งจริงและเท็จ) ใน Lean ค่าความจริงคือ Bool (true / false) และ decide ไล่ตารางให้ทั้งหมด",
      form: R`$$p \to q \equiv \neg p \lor q \qquad \text{Lean (Bool): } \texttt{!p || q}, \quad p \land q = \texttt{p \&\& q}, \quad \neg p = \texttt{!p}$$`,
      warn: R`การไล่ตารางค่าความจริงใช้ได้เมื่อตัวแปรน้อย — 10 ตัวแปรมี $2^{10} = 1024$ แถว จึงต้องใช้การอนุมาน (หมวด 7.3–7.4) แทน`,
      leanPattern: "∀ p q : Bool, … = true := by decide (tautology) · ∃ … := ⟨true, false, rfl⟩ (หาแถวตัวอย่าง)",
      example: {
        title: "ตัวอย่าง: p ∨ ¬p เป็น tautology",
        statement: R`จงแสดงด้วยตารางค่าความจริงว่า $p \lor \neg p$ เป็นจริงทุกกรณี`,
        paper: [
          R`$p = T$: $T \lor F = T$`,
          R`$p = F$: $F \lor T = T$`,
          R`จริงทุกแถว จึงเป็น tautology ∎`
        ],
        lean: R`theorem taut_excluded_middle : ∀ p : Bool, (p || !p) = true := by
  -- decide ไล่ทุกค่าของ p (true, false) แล้วตรวจให้
  decide`
      },
      exercises: [
        {
          id: "lg-t1", source: "slide",
          title: "Self-contradiction",
          statement: R`$p \land \neg p$ เป็นเท็จทุกกรณี (self-contradiction)`,
          lean: R`theorem contra_p_and_not_p : ∀ p : Bool, (p && !p) = false := by
  sorry`,
          solution: R`  decide`,
          paper: [R`$p = T$: $T \land F = F$ และ $p = F$: $F \land T = F$ — เท็จทุกแถว ∎`],
          hints: ["ทำตารางค่าความจริง 2 แถว"],
          leanHints: ["ข้อความที่ไล่ได้ทุกกรณีของ Bool ใช้ decide"]
        },
        {
          id: "lg-t2", source: "slide",
          title: "Contingent: p → q",
          statement: R`$p \to q$ เป็น contingent: มีแถวที่จริงและแถวที่เท็จ`,
          lean: R`theorem contingent_imp :
    (∃ p q : Bool, (!p || q) = true) ∧ (∃ p q : Bool, (!p || q) = false) := by
  sorry`,
          solution: R`  exact ⟨⟨true, true, rfl⟩, ⟨true, false, rfl⟩⟩`,
          paper: [
            R`แถว $p = T, q = T$: $T \to T = T$`,
            R`แถว $p = T, q = F$: $T \to F = F$ ดังนั้นเป็น contingent ∎`
          ],
          hints: ["หาแถวหนึ่งที่จริง และแถวหนึ่งที่เท็จ", "p → q เท็จได้กรณีเดียวเท่านั้น"],
          leanHints: ["ต้องพิสูจน์ (∃ …) ∧ (∃ …) — ให้ตัวอย่างสองชุดในรูป ⟨⟨p, q, rfl⟩, ⟨p, q, rfl⟩⟩", "rfl ให้ Lean คำนวณว่าค่าจริงตามที่อ้าง"]
        },
        {
          id: "lg-t3", source: "slide",
          title: "สมมูลกันด้วยตารางค่าความจริง",
          statement: R`$\neg(p \land q)$ สมมูลกับ $\neg p \lor \neg q$ (ค่าความจริงตรงกันทุกแถว)`,
          lean: R`theorem equiv_de_morgan_bool : ∀ p q : Bool, (!(p && q)) = (!p || !q) := by
  sorry`,
          solution: R`  decide`,
          paper: [R`ไล่ 4 แถว: $(T,T)$: $F = F$, $(T,F)$: $T = T$, $(F,T)$: $T = T$, $(F,F)$: $T = T$ ∎`],
          hints: ["ทำตาราง 4 แถว เทียบสองคอลัมน์"],
          leanHints: ["decide"]
        },
        {
          id: "lg-t4", source: "slide",
          title: "Inconsistent",
          statement: R`ประพจน์ $p \to q$, $p$ และ $\neg q$ ไม่มีทางจริงพร้อมกัน (inconsistent)`,
          lean: R`theorem inconsistent_set :
    ¬ ∃ p q : Bool, (!p || q) = true ∧ p = true ∧ q = false := by
  sorry`,
          solution: R`  decide`,
          paper: [
            R`ถ้า $p = T$ และ $q = F$ แล้ว $p \to q = F$`,
            R`จึงไม่มีแถวใดที่ทั้งสามประพจน์จริงพร้อมกัน ∎`
          ],
          hints: ["ดูเฉพาะแถวที่ p จริงและ q เท็จ"],
          leanHints: ["decide ไล่ทุกค่าของ p, q ให้ได้ แม้มี ¬ ∃ อยู่ข้างหน้า"]
        },
        {
          id: "lg-t5", source: "slide",
          title: "((p ∨ q) ∧ ¬p) → q เป็น tautology",
          statement: R`จงพิสูจน์ว่า $((p \lor q) \land \neg p) \to q$ เป็น tautology <span class="muted">(ข้อนี้ใช้ประพจน์ P Q : Prop และพิสูจน์ด้วยการอนุมาน ไม่ใช่ตาราง)</span>`,
          lean: R`theorem taut_ds (P Q : Prop) : (P ∨ Q) ∧ ¬P → Q := by
  sorry`,
          solution: R`  rintro ⟨hpq, hnp⟩
  rcases hpq with hp | hq
  · exact absurd hp hnp
  · exact hq`,
          paper: [
            R`สมมติ $(p \lor q) \land \neg p$ แยกกรณีของ $p \lor q$`,
            R`กรณี $p$: ขัดแย้งกับ $\neg p$ (จากสิ่งที่ขัดแย้งสรุปอะไรก็ได้)`,
            R`กรณี $q$: ได้ $q$ ทันที ดังนั้นเป็นจริงทุกกรณี ∎`
          ],
          hints: ["นี่คือกฎ Disjunctive Syllogism ในรูปประพจน์เดียว", "แยกกรณีของ p ∨ q"],
          leanHints: [
            "rintro ⟨hpq, hnp⟩ รับสมมติฐาน ∧ และแตกเป็นสองส่วน",
            "rcases hpq with hp | hq แยกกรณี",
            "absurd hp hnp : จาก P และ ¬P สรุปอะไรก็ได้"
          ]
        }
      ]
    },

    // ───────────────────────────── REPLACEMENT ─────────────────────────────
    {
      id: "replacement",
      name: "Rules of Replacement",
      th: "กฎการแทนที่",
      idea: "กฎการแทนที่คือคู่ประพจน์ที่สมมูลกัน (≡) จึงแทนกันได้ในทุกตำแหน่ง ใน Lean การสมมูลคือ ↔ พิสูจน์สองทิศทางด้วย constructor แต่ละทิศคือการอนุมานจากซ้ายไปขวาและขวาไปซ้าย",
      form: R`$$\text{DM: } \neg(P \lor Q) \equiv \neg P \land \neg Q \quad \text{Trans: } P \to Q \equiv \neg Q \to \neg P \quad \text{Impl: } P \to Q \equiv \neg P \lor Q$$
$$\text{Exp: } P \to (Q \to R) \equiv (P \land Q) \to R \quad \text{Dist: } P \land (Q \lor R) \equiv (P \land Q) \lor (P \land R)$$`,
      warn: R`บางกฎ (Double Negation, Material Implication, Transposition ทิศกลับ) ต้องใช้หลัก “ทุกประพจน์จริงหรือเท็จ” — ใน Lean คือ <code>by_contra</code> หรือ <code>by_cases</code>`,
      leanPattern: "constructor → (ทิศ →) intro h … → (ทิศ ←) intro h …",
      example: {
        title: "ตัวอย่างจากสไลด์: De Morgan (DM)",
        statement: R`$\neg(P \lor Q) \equiv \neg P \land \neg Q$`,
        paper: [
          R`(→) สมมติ $\neg(P \lor Q)$ ถ้า $P$ จริงจะได้ $P \lor Q$ ขัดแย้ง ดังนั้น $\neg P$ ในทำนองเดียวกัน $\neg Q$`,
          R`(←) สมมติ $\neg P \land \neg Q$ ถ้า $P \lor Q$ ทั้งสองกรณีขัดแย้ง ดังนั้น $\neg(P \lor Q)$ ∎`
        ],
        lean: R`theorem dm_not_or (P Q : Prop) : ¬(P ∨ Q) ↔ ¬P ∧ ¬Q := by
  constructor
  · intro h
    -- ¬P คือ P → False: ถ้าได้ P ก็ได้ P ∨ Q ขัดกับ h
    exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩
  · rintro ⟨hnp, hnq⟩ (hp | hq)
    · exact hnp hp
    · exact hnq hq`
      },
      exercises: [
        {
          id: "lg-r1", source: "slide",
          title: "Transposition (Trans)",
          statement: R`$P \to Q \equiv \neg Q \to \neg P$`,
          lean: R`theorem rule_trans (P Q : Prop) : (P → Q) ↔ (¬Q → ¬P) := by
  sorry`,
          solution: R`  constructor
  · intro h hnq hp
    exact hnq (h hp)
  · intro h hp
    by_contra hnq
    exact h hnq hp`,
          paper: [
            R`(→) สมมติ $P \to Q$ และ $\neg Q$ ถ้า $P$ จะได้ $Q$ ขัดกับ $\neg Q$ ดังนั้น $\neg P$`,
            R`(←) สมมติ $\neg Q \to \neg P$ และ $P$ ถ้า $\neg Q$ จะได้ $\neg P$ ขัดกับ $P$ ดังนั้น $Q$ ∎`
          ],
          hints: ["นี่คือหลักการพิสูจน์โดยแย้งสลับที่ในบทที่ 3", "ทิศกลับต้องใช้การพิสูจน์โดยข้อขัดแย้ง"],
          leanHints: [
            "ทิศ →: intro h hnq hp แล้ว exact hnq (h hp)",
            "ทิศ ←: intro h hp แล้ว by_contra hnq — เป้าหมายเป็น False",
            "h hnq : ¬P และ ¬P กับ hp ให้ False"
          ]
        },
        {
          id: "lg-r2", source: "slide",
          title: "Material Implication (Impl)",
          statement: R`$P \to Q \equiv \neg P \lor Q$`,
          lean: R`theorem rule_impl (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q) := by
  sorry`,
          solution: R`  constructor
  · intro h
    by_cases hp : P
    · exact Or.inr (h hp)
    · exact Or.inl hp
  · rintro (hnp | hq) hp
    · exact absurd hp hnp
    · exact hq`,
          paper: [
            R`(→) แยกกรณี: ถ้า $P$ จริงจะได้ $Q$ จึงได้ $\neg P \lor Q$ ถ้า $P$ เท็จก็ได้ $\neg P$`,
            R`(←) สมมติ $\neg P \lor Q$ และ $P$: กรณี $\neg P$ ขัดแย้ง กรณี $Q$ ได้ทันที ∎`
          ],
          hints: ["ทิศ → แยกกรณีว่า P จริงหรือเท็จ"],
          leanHints: [
            "by_cases hp : P แยกกรณี hp : P และ hp : ¬P",
            "ทิศ ←: rintro (hnp | hq) hp รับ ¬P ∨ Q (แยกกรณีทันที) และ P"
          ]
        },
        {
          id: "lg-r3", source: "slide",
          title: "Exportation (Exp)",
          statement: R`$P \to (Q \to R) \equiv (P \land Q) \to R$`,
          lean: R`theorem rule_exp (P Q R : Prop) : (P → (Q → R)) ↔ (P ∧ Q → R) := by
  sorry`,
          solution: R`  constructor
  · rintro h ⟨hp, hq⟩
    exact h hp hq
  · intro h hp hq
    exact h ⟨hp, hq⟩`,
          paper: [
            R`(→) สมมติ $P \land Q$ ได้ $P$ และ $Q$ ใช้ MP สองครั้งกับ $P \to (Q \to R)$ ได้ $R$`,
            R`(←) สมมติ $P$ และ $Q$ รวมเป็น $P \land Q$ (Conj) แล้วใช้ MP ได้ $R$ ∎`
          ],
          hints: ["“ถ้า P แล้ว (ถ้า Q แล้ว R)” กับ “ถ้า P และ Q แล้ว R” มีความหมายเดียวกัน"],
          leanHints: ["rintro h ⟨hp, hq⟩ แตก P ∧ Q ตอนรับ", "⟨hp, hq⟩ สร้าง P ∧ Q"]
        },
        {
          id: "lg-r4", source: "slide",
          title: "Distribution (Dist)",
          statement: R`$P \land (Q \lor R) \equiv (P \land Q) \lor (P \land R)$`,
          lean: R`theorem rule_dist (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  sorry`,
          solution: R`  constructor
  · rintro ⟨hp, hq | hr⟩
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hr⟩
  · rintro (⟨hp, hq⟩ | ⟨hp, hr⟩)
    · exact ⟨hp, Or.inl hq⟩
    · exact ⟨hp, Or.inr hr⟩`,
          paper: [
            R`(→) มี $P$ และแยกกรณี $Q$ หรือ $R$ ได้ $P \land Q$ หรือ $P \land R$`,
            R`(←) ทั้งสองกรณีมี $P$ และมี $Q$ หรือ $R$ ∎`
          ],
          hints: ["แยกกรณีของ ∨ ทั้งสองทิศ"],
          leanHints: ["rintro ⟨hp, hq | hr⟩ แตก ∧ และแยกกรณี ∨ ในครั้งเดียว", "ทิศ ←: rintro (⟨hp, hq⟩ | ⟨hp, hr⟩)"]
        },
        {
          id: "lg-r5", source: "slide",
          title: "Double Negation (DN)",
          statement: R`$\neg\neg P \equiv P$`,
          lean: R`theorem rule_dn (P : Prop) : ¬¬P ↔ P := by
  sorry`,
          solution: R`  constructor
  · intro h
    by_contra hn
    exact h hn
  · intro hp hn
    exact hn hp`,
          paper: [
            R`(→) สมมติ $\neg\neg P$ ถ้า $\neg P$ จะขัดแย้ง ดังนั้น $P$`,
            R`(←) สมมติ $P$ ถ้า $\neg P$ ขัดแย้ง ดังนั้น $\neg\neg P$ ∎`
          ],
          hints: ["¬P หมายถึง “P นำไปสู่ข้อขัดแย้ง”"],
          leanHints: ["ทิศ → ใช้ by_contra hn แล้ว h hn : False", "ทิศ ←: ¬¬P คือ ¬P → False จึง intro hp hn"]
        },
        {
          id: "lg-r6", source: "slide",
          title: "Material Equivalence (Equiv)",
          statement: R`$P \leftrightarrow Q \equiv (P \land Q) \lor (\neg P \land \neg Q)$`,
          lean: R`theorem rule_equiv (P Q : Prop) : (P ↔ Q) ↔ (P ∧ Q) ∨ (¬P ∧ ¬Q) := by
  sorry`,
          solution: R`  constructor
  · intro h
    by_cases hp : P
    · exact Or.inl ⟨hp, h.mp hp⟩
    · exact Or.inr ⟨hp, fun hq => hp (h.mpr hq)⟩
  · rintro (⟨hp, hq⟩ | ⟨hnp, hnq⟩)
    · exact ⟨fun _ => hq, fun _ => hp⟩
    · exact ⟨fun hp => absurd hp hnp, fun hq => absurd hq hnq⟩`,
          note: "ข้อนี้ปิดด้วย tauto ได้ในบรรทัดเดียว แต่ควรลองเขียนเองเพื่อฝึกใช้ ↔",
          paper: [
            R`(→) แยกกรณี $P$: ถ้า $P$ จริง จาก $P \leftrightarrow Q$ ได้ $Q$ ถ้า $P$ เท็จ ได้ $Q$ เท็จด้วย`,
            R`(←) กรณี $P \land Q$: ทั้งสองทิศจริง กรณี $\neg P \land \neg Q$: ทั้งสองทิศจริงเพราะสมมติฐานเท็จ ∎`
          ],
          hints: ["P ↔ Q จริงเมื่อ P กับ Q มีค่าความจริงเหมือนกัน", "แยกกรณีว่า P จริงหรือเท็จ"],
          leanHints: [
            "h.mp : P → Q และ h.mpr : Q → P",
            "สร้าง P ↔ Q ด้วย ⟨ทิศ →, ทิศ ←⟩ เช่น ⟨fun _ => hq, fun _ => hp⟩"
          ]
        }
      ]
    },

    // ───────────────────────────── INFERENCE ─────────────────────────────
    {
      id: "inference",
      name: "Rules of Inference",
      th: "กฎการอนุมาน และ Direct Deduction",
      idea: "กฎการอนุมานบอกว่าจากข้อตั้ง (premise) ใดสรุปอะไรได้บ้าง การอนุมานแบบตรง (direct deduction) เขียนเป็นลำดับบรรทัด แต่ละบรรทัดอ้างกฎและบรรทัดที่ใช้ ใน Lean ข้อตั้งคือสมมติฐาน h1 h2 … และแต่ละบรรทัดคือ have",
      form: R`$$\text{MP: } P \to Q,\ P \vdash Q \quad \text{MT: } P \to Q,\ \neg Q \vdash \neg P \quad \text{DS: } P \lor Q,\ \neg P \vdash Q$$
$$\text{HS: } P \to Q,\ Q \to R \vdash P \to R \quad \text{CD: } (P \to Q) \land (R \to S),\ P \lor R \vdash Q \lor S \quad \text{Abs: } P \to Q \vdash P \to (P \land Q)$$`,
      leanPattern: "MP: h hp · MT: fun hp => hnq (h hp) · Simp: h.1 · Conj: ⟨hp, hq⟩ · Add: Or.inl hp · DS: rcases + absurd",
      example: {
        title: "ตัวอย่าง: Direct Deduction",
        statement: R`จากข้อตั้ง $C \lor D$, $C \to O$, $D \to M$, $\neg O$ จงอนุมานว่า $M$`,
        paper: [
          R`1. $C \lor D$ (premise) &nbsp; 2. $C \to O$ (premise) &nbsp; 3. $D \to M$ (premise) &nbsp; 4. $\neg O$ (premise)`,
          R`5. $\neg C$ — 2, 4 MT`,
          R`6. $D$ — 1, 5 DS`,
          R`7. $M$ — 3, 6 MP ∎`
        ],
        lean: R`theorem deduction_example (C D O M : Prop)
    (h1 : C ∨ D) (h2 : C → O) (h3 : D → M) (h4 : ¬O) : M := by
  -- 5. ¬C   (2, 4 MT)
  have h5 : ¬C := fun hc => h4 (h2 hc)
  -- 6. D    (1, 5 DS)
  have h6 : D := by
    rcases h1 with hc | hd
    · exact absurd hc h5
    · exact hd
  -- 7. M    (3, 6 MP)
  exact h3 h6`
      },
      exercises: [
        {
          id: "lg-i1", source: "slide",
          title: "Modus Tollens (MT)",
          statement: R`$P \to Q,\ \neg Q \vdash \neg P$`,
          lean: R`theorem rule_mt (P Q : Prop) (h1 : P → Q) (h2 : ¬Q) : ¬P := by
  sorry`,
          solution: R`  intro hp
  exact h2 (h1 hp)`,
          paper: [R`สมมติ $P$ ใช้ MP ได้ $Q$ ขัดกับ $\neg Q$ ดังนั้น $\neg P$ ∎`],
          hints: ["¬P คือ “ถ้า P แล้วเกิดข้อขัดแย้ง”"],
          leanHints: ["เป้าหมาย ¬P คือ P → False จึงเริ่มด้วย intro hp", "h1 hp : Q และ h2 (h1 hp) : False"]
        },
        {
          id: "lg-i2", source: "slide",
          title: "Disjunctive Syllogism (DS)",
          statement: R`$P \lor Q,\ \neg P \vdash Q$`,
          lean: R`theorem rule_ds (P Q : Prop) (h1 : P ∨ Q) (h2 : ¬P) : Q := by
  sorry`,
          solution: R`  rcases h1 with hp | hq
  · exact absurd hp h2
  · exact hq`,
          paper: [R`แยกกรณีของ $P \lor Q$: กรณี $P$ ขัดกับ $\neg P$ กรณี $Q$ ได้ทันที ∎`],
          hints: ["แยกกรณี"],
          leanHints: ["rcases h1 with hp | hq", "กรณีแรก exact absurd hp h2"]
        },
        {
          id: "lg-i3", source: "slide",
          title: "Hypothetical Syllogism (HS)",
          statement: R`$P \to Q,\ Q \to R \vdash P \to R$`,
          lean: R`theorem rule_hs (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) : P → R := by
  sorry`,
          solution: R`  intro hp
  exact h2 (h1 hp)`,
          paper: [R`สมมติ $P$ (conditional proof) MP ได้ $Q$ แล้ว MP อีกครั้งได้ $R$ ∎`],
          hints: ["ต่อลูกโซ่ของเงื่อนไข"],
          leanHints: ["intro hp แล้ว exact h2 (h1 hp)"]
        },
        {
          id: "lg-i4", source: "slide",
          title: "Constructive Dilemma (CD)",
          statement: R`$(P \to Q) \land (R \to S),\ P \lor R \vdash Q \lor S$`,
          lean: R`theorem rule_cd (P Q R S : Prop) (h1 : (P → Q) ∧ (R → S)) (h2 : P ∨ R) :
    Q ∨ S := by
  sorry`,
          solution: R`  obtain ⟨hpq, hrs⟩ := h1
  rcases h2 with hp | hr
  · exact Or.inl (hpq hp)
  · exact Or.inr (hrs hr)`,
          paper: [
            R`จาก (Simp) ได้ $P \to Q$ และ $R \to S$ แยกกรณีของ $P \lor R$`,
            R`กรณี $P$: MP ได้ $Q$ จึงได้ $Q \lor S$ (Add) กรณี $R$: MP ได้ $S$ จึงได้ $Q \lor S$ ∎`
          ],
          hints: ["แยก ∧ ก่อน แล้วแยกกรณีของ ∨"],
          leanHints: ["obtain ⟨hpq, hrs⟩ := h1", "rcases h2 with hp | hr แล้วใช้ Or.inl / Or.inr"]
        },
        {
          id: "lg-i5", source: "slide",
          title: "Absorption (Abs)",
          statement: R`$P \to Q \vdash P \to (P \land Q)$`,
          lean: R`theorem rule_abs (P Q : Prop) (h : P → Q) : P → P ∧ Q := by
  sorry`,
          solution: R`  intro hp
  exact ⟨hp, h hp⟩`,
          paper: [R`สมมติ $P$ MP ได้ $Q$ รวมกัน (Conj) ได้ $P \land Q$ ∎`],
          hints: ["สมมติ P แล้วสร้างทั้งสองส่วนของ ∧"],
          leanHints: ["intro hp แล้ว exact ⟨hp, h hp⟩"]
        },
        {
          id: "lg-i6", source: "slide",
          title: "Activity: อนุมาน s → q",
          statement: R`จากข้อตั้ง $p \to (q \land r)$, $s \to r$, $r \to p$ จงพิสูจน์ $s \to q$`,
          lean: R`theorem activity_s_imp_q (p q r s : Prop)
    (h1 : p → q ∧ r) (h2 : s → r) (h3 : r → p) : s → q := by
  sorry`,
          solution: R`  intro hs
  have hr : r := h2 hs
  have hp : p := h3 hr
  have hqr : q ∧ r := h1 hp
  exact hqr.1`,
          paper: [
            R`4. $s$ — สมมติ (conditional proof)`,
            R`5. $r$ — 2, 4 MP &nbsp; 6. $p$ — 3, 5 MP &nbsp; 7. $q \land r$ — 1, 6 MP`,
            R`8. $q$ — 7 Simp ดังนั้น $s \to q$ ∎`
          ],
          hints: ["สมมติ s แล้วเดินตามลูกโซ่ s → r → p → q ∧ r", "สุดท้ายใช้ Simplification"],
          leanHints: ["intro hs แล้วเขียนแต่ละบรรทัดเป็น have", "hqr.1 คือส่วนซ้ายของ ∧ (Simp)"]
        },
        {
          id: "lg-i7", source: "slide",
          title: "Activity: อนุมาน q",
          statement: R`จากข้อตั้ง $\neg(r \lor s)$, $\neg p \to s$, $p \to q$ จงพิสูจน์ $q$`,
          lean: R`theorem activity_q (p q r s : Prop)
    (h1 : ¬(r ∨ s)) (h2 : ¬p → s) (h3 : p → q) : q := by
  sorry`,
          solution: R`  have hns : ¬s := fun hs => h1 (Or.inr hs)
  have hp : p := by
    by_contra hnp
    exact hns (h2 hnp)
  exact h3 hp`,
          paper: [
            R`4. $\neg r \land \neg s$ — 1 DM &nbsp; 5. $\neg s$ — 4 Simp`,
            R`6. $\neg\neg p$ — 2, 5 MT &nbsp; 7. $p$ — 6 DN`,
            R`8. $q$ — 3, 7 MP ∎`
          ],
          hints: ["ใช้ De Morgan กับ ¬(r ∨ s) เพื่อได้ ¬s", "จาก ¬p → s และ ¬s ใช้ MT"],
          leanHints: [
            "have hns : ¬s := fun hs => h1 (Or.inr hs)",
            "ได้ p ด้วย by_contra hnp แล้ว exact hns (h2 hnp)"
          ]
        }
      ]
    },

    // ───────────────────────────── INDIRECT ─────────────────────────────
    {
      id: "indirect",
      name: "Indirect Deduction",
      th: "การอนุมานโดยอ้อม",
      idea: "Conditional proof: เมื่อต้องการข้อสรุป A → B ให้สมมติ A เพิ่มเป็นข้อตั้งชั่วคราวแล้วอนุมานหา B  Indirect proof: สมมติว่าข้อสรุปเป็นเท็จ ถ้าอนุมานได้ข้อขัดแย้ง แสดงว่าข้อสรุปเป็นจริง",
      form: R`$$\text{Conditional proof: } [A] \;\cdots\; B \;\vdash\; A \to B \qquad \text{Indirect proof: } [\neg C] \;\cdots\; \bot \;\vdash\; C$$`,
      leanPattern: "Conditional proof: intro ha · Indirect proof: by_contra h → … → exact (ข้อขัดแย้ง)",
      example: {
        title: "ตัวอย่างจากสไลด์ (ดัดแปลง): ฝนตก",
        statement: R`ถ้าอุณหภูมิและความดันคงที่ ฝนจะไม่ตก ($T \land P \to \neg R$) · ถ้าอุณหภูมิคงที่ ความดันจะคงที่ ($T \to P$) · ฝนตก ($R$) จงสรุปว่าอุณหภูมิไม่คงที่ ($\neg T$)`,
        paper: [
          R`Indirect proof: สมมติ $T$ (ข้อสรุปเป็นเท็จ)`,
          R`จาก $T \to P$ ได้ $P$ จึงได้ $T \land P$ (Conj) และ $\neg R$ (MP)`,
          R`$\neg R$ ขัดกับข้อตั้ง $R$ ดังนั้น $\neg T$ ∎`
        ],
        lean: R`theorem rain_example (T P R : Prop)
    (h1 : T ∧ P → ¬R) (h2 : T → P) (h3 : R) : ¬T := by
  -- สมมติ T แล้วหาข้อขัดแย้ง
  intro ht
  have hp : P := h2 ht
  have hnr : ¬R := h1 ⟨ht, hp⟩
  exact hnr h3`
      },
      exercises: [
        {
          id: "lg-d1", source: "slide",
          title: "คดีขนแมว",
          statement: R`ฆาตกรคือสมชาย ($A$) หรือสมปอง ($B$) · ถ้าสมชายเป็นฆาตกร จะพบขนแมวในที่เกิดเหตุ ($A \to C$) · ไม่พบขนแมว ($\neg C$) จงสรุปว่าสมปองคือฆาตกร`,
          lean: R`theorem cat_hair (A B C : Prop) (h1 : A ∨ B) (h2 : A → C) (h3 : ¬C) : B := by
  sorry`,
          solution: R`  have hna : ¬A := fun ha => h3 (h2 ha)
  rcases h1 with ha | hb
  · exact absurd ha hna
  · exact hb`,
          paper: [
            R`4. $\neg A$ — 2, 3 MT`,
            R`5. $B$ — 1, 4 DS ∎`
          ],
          hints: ["ใช้ MT หาว่าสมชายไม่ใช่ฆาตกร", "แล้วใช้ DS"],
          leanHints: ["have hna : ¬A := fun ha => h3 (h2 ha)", "แยกกรณี h1 แล้วใช้ absurd"]
        },
        {
          id: "lg-d2", source: "extra",
          title: "Indirect proof",
          statement: R`จากข้อตั้ง $P \to Q$, $Q \to R$, $\neg R$ จงพิสูจน์ $\neg P$ ด้วยการอนุมานโดยอ้อม`,
          lean: R`theorem indirect_not_p (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (h3 : ¬R) : ¬P := by
  sorry`,
          solution: R`  intro hp
  exact h3 (h2 (h1 hp))`,
          paper: [
            R`สมมติ $P$ (ปฏิเสธข้อสรุป $\neg P$)`,
            R`MP สองครั้งได้ $R$ ขัดกับ $\neg R$ ดังนั้น $\neg P$ ∎`
          ],
          hints: ["สมมติ P แล้วเดินตามลูกโซ่"],
          leanHints: ["intro hp แล้ว exact h3 (h2 (h1 hp))"]
        },
        {
          id: "lg-d3", source: "extra",
          title: "พิสูจน์ ∨ โดยอ้อม",
          statement: R`จากข้อตั้ง $\neg P \to Q$ จงพิสูจน์ $P \lor Q$`,
          lean: R`theorem indirect_or (P Q : Prop) (h : ¬P → Q) : P ∨ Q := by
  sorry`,
          solution: R`  by_contra hn
  push Not at hn
  exact hn.2 (h hn.1)`,
          paper: [
            R`สมมติ $\neg(P \lor Q)$ จาก DM ได้ $\neg P \land \neg Q$`,
            R`จาก $\neg P$ และข้อตั้ง ได้ $Q$ ขัดกับ $\neg Q$ ดังนั้น $P \lor Q$ ∎`
          ],
          hints: ["ปฏิเสธข้อสรุปแล้วใช้ De Morgan"],
          leanHints: [
            "by_contra hn แล้ว push Not at hn จะได้ hn : ¬P ∧ ¬Q",
            "hn.1 : ¬P, hn.2 : ¬Q และ h hn.1 : Q"
          ]
        },
        {
          id: "lg-d4", source: "extra",
          title: "Proof by cases ในตรรกศาสตร์",
          statement: R`จากข้อตั้ง $P \lor Q$, $P \to R$, $Q \to R$ จงพิสูจน์ $R$`,
          lean: R`theorem by_cases_r (P Q R : Prop) (h1 : P ∨ Q) (h2 : P → R) (h3 : Q → R) : R := by
  sorry`,
          solution: R`  rcases h1 with hp | hq
  · exact h2 hp
  · exact h3 hq`,
          paper: [R`CD ได้ $R \lor R$ แล้ว Taut ได้ $R$ (หรือแยกกรณีของ $P \lor Q$ แต่ละกรณีได้ $R$) ∎`],
          hints: ["ทั้งสองกรณีนำไปสู่ R"],
          leanHints: ["rcases h1 with hp | hq"]
        }
      ]
    }
  ];

  const warmup = {
    id: "lg-w1", source: "extra",
    title: "อุ่นเครื่อง: Modus Ponens",
    statement: R`$P \to Q,\ P \vdash Q$`,
    lean: R`theorem rule_mp (P Q : Prop) (h1 : P → Q) (h2 : P) : Q := by
  sorry`,
    solution: R`  exact h1 h2`,
    paper: [R`จาก $P \to Q$ และ $P$ ได้ $Q$ (MP) ∎`],
    hints: ["นี่คือกฎ Modus Ponens"],
    leanHints: ["ใน Lean หลักฐานของ P → Q คือฟังก์ชัน: ใส่หลักฐานของ P เข้าไปได้หลักฐานของ Q", "exact h1 h2"]
  };

  const RULES = ["MP", "MT", "DS", "HS", "CD", "Simp", "Conj", "Add", "Abs"];
  const quiz = [
    { q: R`$P \to Q,\ \neg Q \;\vdash\; \neg P$ ใช้กฎใด`, options: RULES, answer: 1, why: "Modus Tollens: ปฏิเสธผลจึงปฏิเสธเหตุ" },
    { q: R`$P \lor Q,\ \neg Q \;\vdash\; P$ ใช้กฎใด`, options: RULES, answer: 2, why: "Disjunctive Syllogism (สลับที่ด้วย Com ก่อน)" },
    { q: R`$A \to B,\ B \to C \;\vdash\; A \to C$ ใช้กฎใด`, options: RULES, answer: 3, why: "Hypothetical Syllogism: ต่อลูกโซ่เงื่อนไข" },
    { q: R`$P \land Q \;\vdash\; Q$ ใช้กฎใด`, options: RULES, answer: 5, why: "Simplification (ร่วมกับ Com)" },
    { q: R`$P \;\vdash\; P \lor \neg R$ ใช้กฎใด`, options: RULES, answer: 7, why: "Addition: เติม ∨ อะไรก็ได้" },
    { q: R`ประพจน์ $(p \to q) \land p \land \neg q$ เป็น`, options: ["Tautology", "Self-contradiction", "Contingent"], answer: 1,
      why: R`ถ้า $p$ จริงและ $q$ เท็จ แล้ว $p \to q$ เท็จ จึงเท็จทุกแถว` },
    { q: R`ประพจน์ $p \to (q \to p)$ เป็น`, options: ["Tautology", "Self-contradiction", "Contingent"], answer: 0,
      why: R`เท็จได้เฉพาะเมื่อ $p$ จริงและ $q \to p$ เท็จ ซึ่งต้องการ $p$ เท็จ — เป็นไปไม่ได้` },
    { q: R`ประพจน์ $p \land (q \lor \neg q)$ เป็น`, options: ["Tautology", "Self-contradiction", "Contingent"], answer: 2,
      why: R`สมมูลกับ $p$ จึงจริงหรือเท็จตามค่า $p$` },
    { q: R`$\neg(P \land Q)$ สมมูลกับข้อใด`, options: ["¬P ∧ ¬Q", "¬P ∨ ¬Q", "P → ¬Q และ ¬P ∨ ¬Q (ทั้งคู่)", "¬P → Q"], answer: 2,
      why: R`De Morgan ได้ $\neg P \lor \neg Q$ และ Impl ได้ $P \to \neg Q$` },
    { q: R`ตารางค่าความจริงของประพจน์ที่มี 5 ตัวแปรมีกี่แถว`, options: ["10", "25", "32", "120"], answer: 2,
      why: R`แต่ละตัวแปรมี 2 ค่า: $2^5 = 32$` }
  ];

  const defs = [
    { term: "Tautology", def: "จริงทุกกรณี" },
    { term: "Self-contradiction", def: "เท็จทุกกรณี" },
    { term: "Contingent", def: "มีทั้งกรณีจริงและเท็จ" },
    { term: "Consistent / Inconsistent", def: "หลายประพจน์มี / ไม่มี กรณีที่จริงพร้อมกัน" },
    { term: "Logically equivalent", def: R`ค่าความจริงตรงกันทุกกรณี — ใน Lean: <code>P ↔ Q</code>` },
    { term: "ตัวเชื่อมใน Lean", def: R`<code>∧</code> และ, <code>∨</code> หรือ, <code>¬</code> นิเสธ, <code>→</code> ถ้า…แล้ว, <code>↔</code> ก็ต่อเมื่อ` },
    { term: "Bool", def: R`ค่าความจริง <code>true</code> / <code>false</code> ตัวดำเนินการ <code>&&</code>, <code>||</code>, <code>!</code>` }
  ];

  const tactics = [
    ["exact h1 h2", "Modus Ponens: หลักฐานของ P → Q ใส่หลักฐานของ P ได้หลักฐานของ Q", "MP"],
    ["intro hp", "สมมติ P เมื่อเป้าหมายเป็น P → Q หรือ ¬P", "Conditional proof"],
    ["⟨hp, hq⟩  /  h.1, h.2", "สร้าง P ∧ Q / ดึงส่วนซ้าย-ขวาของ ∧", "Conj / Simp"],
    ["Or.inl hp  /  Or.inr hq", "สร้าง P ∨ Q จากฝั่งใดฝั่งหนึ่ง", "Add"],
    ["rcases h with hp | hq", "แยกกรณีของ P ∨ Q", "แยกกรณี (ใช้ใน DS, CD)"],
    ["rintro ⟨hp, hq⟩", "รับสมมติฐานแล้วแตก ∧ ทันที", "สมมติแล้ว Simp"],
    ["absurd hp hnp", "จาก P และ ¬P สรุปอะไรก็ได้", "ข้อขัดแย้ง"],
    ["by_contra h", "สมมติข้อสรุปเป็นเท็จ แล้วต้องหาข้อขัดแย้ง", "Indirect proof"],
    ["by_cases hp : P", "แยกกรณี P จริง / P เท็จ", "แยกกรณีตามค่าความจริง"],
    ["push Not at h", "ดัน ¬ เข้าข้างใน (De Morgan)", "DM"],
    ["decide", "ไล่ตารางค่าความจริงของ Bool ทุกแถว", "ตารางค่าความจริง"],
    ["tauto", "ปิดเป้าหมายที่เป็น tautology อัตโนมัติ", "ตรวจว่าเป็น tautology"]
  ];

  const symbols = [
    ["\\and", "∧"], ["\\or", "∨"], ["\\neg", "¬"], ["\\to", "→"], ["\\iff", "↔"], ["\\<", "⟨"], ["\\>", "⟩"],
    ["\\|-", "⊢"], ["\\bot", "⊥"]
  ];

  window.CHAPTER_DATA.logic = {
    id: "logic", no: 7, title: "Propositional Logic and Logic Inference",
    sections, quiz, defs, tactics, warmup,
    quizTitle: "กฎการอนุมานและการจำแนกประพจน์",
    quizSubtitle: "แต่ละขั้นใช้กฎใด และประพจน์เป็น tautology, contradiction หรือ contingent",
    intro: {
      title: "Lean สำหรับตรรกศาสตร์",
      subtitle: "ใน Lean การพิสูจน์ประพจน์คือการอนุมาน: สมมติฐานคือข้อตั้ง แต่ละ tactic คือกฎหนึ่งข้อ",
      lead: R`ถ้ายังไม่เคยใช้ Lean ให้เริ่มที่หน้า <a href="proofs.html#lean">เริ่มต้นกับ Lean ของบทที่ 3</a> ก่อน บทนี้ใช้ตัวแปรประพจน์ <code>P Q R : Prop</code> ตรง ๆ`,
      symbols,
      tacticsTitle: "Tactic เทียบกับกฎการอนุมาน",
      after: R`<p><b>Prop กับ Bool:</b> <code>Prop</code> คือประพจน์ที่ต้องพิสูจน์ (ใช้ในหมวด 7.2–7.4) ส่วน <code>Bool</code> คือค่าความจริงที่คำนวณได้ (ใช้ทำตารางค่าความจริงในหมวด 7.1)</p>`
    }
  };
})();
