// โครงสร้างรายวิชา Discrete Structure (ตามเว็บรายวิชา)
// status: "ready" = มีแบบฝึกหัดแล้ว, "soon" = กำลังพัฒนา
window.COURSE = [
  {
    id: "intro", no: 1, title: "Introduction", th: "บทนำ",
    topics: ["ภาพรวมรายวิชา, เริ่มต้นกับ Lean", "And, Or, Implies", "For all, There exists", "Discrete vs Continuous"],
    status: "ready", href: "intro.html"
  },
  {
    id: "set", no: 2, title: "Set, Relation, Function", th: "เซต ความสัมพันธ์ และฟังก์ชัน",
    topics: ["Set", "Relation", "Function"],
    status: "ready", href: "set.html"
  },
  {
    id: "proofs", no: 3, title: "Proofs and Induction", th: "การพิสูจน์และอุปนัยเชิงคณิตศาสตร์",
    topics: [
      "Direct Proof",
      "Proof by Contrapositive",
      "Proof by Contradiction",
      "Proof by Cases and Examples",
      "Proof by Induction"
    ],
    status: "ready", href: "proofs.html"
  },
  {
    id: "number", no: 4, title: "Number Theory", th: "ทฤษฎีจำนวน",
    topics: ["Divisibility", "Prime & Factorization", "Greatest Common Divisor", "Modular Arithmetic"],
    status: "ready", href: "number.html"
  },
  {
    id: "counting", no: 5, title: "Counting", th: "การนับ",
    topics: ["Rules of sum, Rules of product", "Permutation, Combination", "Pigeonhole principle", "Inclusion / Exclusion"],
    status: "ready", href: "counting.html"
  },
  {
    id: "probability", no: 6, title: "Probability", th: "ความน่าจะเป็น",
    topics: ["Basic probability", "Event relations", "Conditional probability", "Bayes' Theorem"],
    status: "ready", href: "probability.html"
  },
  {
    id: "logic", no: 7, title: "Propositional Logic and Logic Inference", th: "ตรรกศาสตร์และการอนุมาน",
    topics: ["Truth Tables", "Rules of Replacement", "Rules of Inference", "Indirect Deduction"],
    status: "ready", href: "logic.html"
  },
  {
    id: "graph", no: 8, title: "Graph Theory", th: "ทฤษฎีกราฟ",
    topics: ["Graph terminology, Degree", "Handshaking theorem", "Special graphs (Kn, Cn)", "Paths, Connectivity, Coloring"],
    status: "ready", href: "graph.html"
  }
];
