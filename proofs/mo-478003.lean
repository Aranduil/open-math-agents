import OMAStatements.S_mo_478003

open TensorProduct OMA.S_mo_478003 in
theorem OMA.solution : type_of% @OMA.S_mo_478003.main := by
  intro K C _ _ _ _ Δ P D m s d b hss hdd hsd hsm ha hc
  -- 移位括号的显式公式
  have hb : ∀ x y, b x y = d (m (s x) y) - m (d (s x)) y - m x (d y) := fun x y => by
    ext c
    simp [b, dualOp, cobracket, dualDistrib, map_map]
    rfl
  have ho : ∀ x y, s (b x y) = -b (s x) (s y) := fun x y => by
    simp [hb, hsd, hsm]
    abel
  -- 平方为零使 d 本身也成为移位括号的导子。
  have hd : ∀ x y, d (b x y) = b (d x) y - b (s x) (d y) := fun x y => by
    simp [hb, hsd, hss, hdd]
  have odd : ∀ (p : Bool) x, s x = signed p x → s (d x) = signed (!p) (d x) := fun p x hx => by
    cases p <;> simp [signed, hsd, hx]
  refine Iff.trans (forall₅_congr fun p q x y z => forall₂_congr fun hx hy =>
    (?_ : _ ↔ _ = m (b x y) z + signed (!p && q) (m y (b x z))))
    ⟨fun hl => ⟨hb, ho, fun p q x y z hx hy => ⟨?_, hl p q x y z hx hy, ?_⟩⟩,
      fun h p q x y z hx hy => (h.2.2 p q x y z hx hy).2.1⟩
  · -- 七项公式与 Leibniz 律的两边之差只相差第一个变量的奇偶符号。
    cases p <;> cases q <;> simp [signed, ← ha, hb, hx, hc _ _ _ _ hy hx,
      hc _ _ _ _ hy (odd _ _ hx)] <;> constructor <;> intro h <;>
      first
      | linear_combination (norm := abel1) h
      | linear_combination (norm := abel1) -h
  · -- 余反对称
    cases p <;> cases q <;> simp [signed, hb, hx, hy, hc _ _ _ _ hx hy,
      hc _ _ _ _ (odd _ _ hx) hy, hc _ _ _ _ hx (odd _ _ hy)] <;> abel
  · -- 余 Jacobi：展开内层括号，把 d 移过外层括号，再分别对 x、d x 应用 Leibniz 律。
    have move : b x (d (m y z)) = signed p (b (d x) (m y z) - d (b x (m y z))) := by
      cases p <;> simp [signed, hd, hx]
    cases p <;> cases q <;> simp [signed, move, hd, hx, hy, ho, hb y z, hb (b x y), hb y (b x z),
      hl _ _ _ _ _ hx hy, hl _ _ _ _ _ (odd _ _ hx) hy, hl _ _ _ _ _ hx (odd _ _ hy)] <;> abel
