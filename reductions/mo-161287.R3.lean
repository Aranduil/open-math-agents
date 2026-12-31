import OMAStatements.S_mo_161287

open OMA.S_mo_161287 SimpleGraph

namespace OMA.R_mo_161287_R3

-- 由三个置换刻画的有限、平面、无桥超地图可以用四种颜色给面着色。
def H1 : Prop :=
  ∀ (D : Type) [Finite D] (e v f : Equiv.Perm D),
    (let link := fun x y : D => y = e x ∨ y = v x ∨ y = f x
    let comps : Setoid D := ⟨Relation.EqvGen link, Relation.EqvGen.is_equivalence _⟩
    let cyc := fun g : Equiv.Perm D => Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))
    v * f * e = 1 ∧
    Nat.card D + 2 * Nat.card (Quotient comps) = cyc e + cyc v + cyc f ∧
    ∀ x, ¬ f.SameCycle x (e x)) →
    (∃ k : D → Fin 4, (∀ x, k (e x) ≠ k x) ∧ ∀ x, k (f x) = k x)

-- 把有限区域地图离散化为超地图，并将面着色传回各顶点。
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (q : Fin n → ℝ × ℝ) (m : ℝ × ℝ → Set (ℝ × ℝ)),
    ((∀ a, q a ∈ m (q a)) ∧
    (∀ x y, y ∈ m x → x ∈ m y) ∧
    (∀ x y, y ∈ m x → m y ⊆ m x) ∧
    (∀ x, IsOpen (m x) ∧ IsPreconnected (m x)) ∧
    (∃ k : ℕ, ∃ g : ℕ → ℝ × ℝ, ∀ x, x ∈ m x → ∃ i < k, x ∈ m (g i)) ∧
    ∀ a b, G.Adj a b → q b ∉ m (q a) ∧
      ∃ z, (∃ u : ℕ → ℝ × ℝ, ∀ y, y ∈ m y ∧ z ∈ closure (m y) →
        ∃ i < 2, y ∈ m (u i) ∧ z ∈ closure (m (u i))) ∧
          z ∈ closure (m (q a)) ∧ z ∈ closure (m (q b))) →
    ∃ (D : Type) (_ : Finite D) (e v f : Equiv.Perm D),
      (let link := fun x y : D => y = e x ∨ y = v x ∨ y = f x
    let comps : Setoid D := ⟨Relation.EqvGen link, Relation.EqvGen.is_equivalence _⟩
    let cyc := fun g : Equiv.Perm D => Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))
    v * f * e = 1 ∧
    Nat.card D + 2 * Nat.card (Quotient comps) = cyc e + cyc v + cyc f ∧
    ∀ x, ¬ f.SameCycle x (e x)) ∧
      ((∃ k : D → Fin 4, (∀ x, k (e x) ≠ k x) ∧ ∀ x, k (f x) = k x) → G.Colorable 4)

-- 每条边的中点同时位于两个对应区域的闭包中，且没有第三个区域经过。
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Fin n → Plane), PlaneDrawing G p →
    ∃ (q : Fin n → ℝ × ℝ) (m : ℝ × ℝ → Set (ℝ × ℝ)),
    (∀ a, q a ∈ m (q a)) ∧
    (∀ x y, y ∈ m x → x ∈ m y) ∧
    (∀ x y, y ∈ m x → m y ⊆ m x) ∧
    (∀ x, IsOpen (m x) ∧ IsPreconnected (m x)) ∧
    (∃ k : ℕ, ∃ g : ℕ → ℝ × ℝ, ∀ x, x ∈ m x → ∃ i < k, x ∈ m (g i)) ∧
    ∀ a b, G.Adj a b → q b ∉ m (q a) ∧
      ∃ z, (∃ u : ℕ → ℝ × ℝ, ∀ y, y ∈ m y ∧ z ∈ closure (m y) →
        ∃ i < 2, y ∈ m (u i) ∧ z ∈ closure (m (u i))) ∧
          z ∈ closure (m (q a)) ∧ z ∈ closure (m (q b))

-- 正二十面体与单位正三角形。
def H4 : Prop := (1/4 : ℝ) ∈ planarRatios ∧ (1/3 : ℝ) ∈ matchstickRatios

theorem ratio_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) (hc : G.Colorable 4) :
    (1 / 4 : ℝ) ≤ ratio G := by
  obtain ⟨f⟩ := hc
  have h : n ≤ 4 * G.indepNum := by
    by_contra! hlt
    obtain ⟨c, h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v => f v)
      (n := G.indepNum) (by simpa using hlt)
    apply h.not_ge
    apply IsIndepSet.card_le_indepNum
    intro a ha b hb _
    exact f.not_adj_of_mem_colorClass (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  rw [ratio, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm _ (4 : ℝ)]
  exact_mod_cast h

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_161287.main := by
  intro color disc draw examples
  have bound (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 0 < n) (p : Fin n → Plane)
      (hp : PlaneDrawing G p) : (1/4 : ℝ) ≤ ratio G := by
    obtain ⟨q,m,hm⟩ := draw n G p hp
    obtain ⟨D,inst,e,v,f,hg,hc⟩ := disc n G q m hm
    exact ratio_bound G hn (hc (@color D inst e v f hg))
  refine ⟨⟨examples.1,?_⟩,?_,examples.2⟩
  · rintro _ ⟨n,G,hn,_,⟨p,hp⟩,rfl⟩
    exact bound n G hn p hp
  · rintro _ ⟨n,G,hn,⟨p,hp,_⟩,rfl⟩
    exact bound n G hn p hp

end OMA.R_mo_161287_R3
