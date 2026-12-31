import OMAReductions.R_mo_161287_R3

namespace OMA.R_mo_161287_R3_H1_R1

-- 放电引理。把初始电荷按规则转移后，每个面的电荷至多为零。
def H1 : Prop :=
  let cyc := fun {D : Type} (g : Equiv.Perm D) =>
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))
  let ok := fun (D : Type) (e v f : Equiv.Perm D) =>
    let link := fun x y : D => y = e x ∨ y = v x ∨ y = f x
    let comps : Setoid D := ⟨Relation.EqvGen link, Relation.EqvGen.is_equivalence _⟩
    v * f * e = 1 ∧
    Nat.card D + 2 * Nat.card (Quotient comps) = cyc e + cyc v + cyc f ∧
    ∀ x, ¬ f.SameCycle x (e x)
  let plain := fun {D : Type} (e : Equiv.Perm D) => ∀ x, e (e x) = x ∧ e x ≠ x
  let col := fun {D : Type} (e f : Equiv.Perm D) =>
    ∃ k : D → Fin 4, (∀ x, k (e x) ≠ k x) ∧ ∀ x, k (f x) = k x
  let crit := fun (D : Type) (e v f : Equiv.Perm D) =>
    ok D e v f ∧ plain e ∧ (∀ x, v (v (v x)) = x) ∧ (∀ x, ¬ f.SameCycle x (v x)) ∧
    ¬ col e f ∧ (∀ x, 5 ≤ Function.minimalPeriod f x) ∧
    ∀ (T : Type) [Finite T] (a b c : Equiv.Perm T),
      ok T a b c → plain a → cyc c < cyc f → col a c
  ∀ (D : Type) [Fintype D] (e v f : Equiv.Perm D), crit D e v f →
    ∃ out : D → ℤ, 0 ≤ ∑ y, out y ∧
      ∀ z, 10 * (6 - (Function.minimalPeriod f z : ℤ)) +
        ∑ i ∈ Finset.range (Function.minimalPeriod f z), out ((⇑f)^[i] z) ≤ 0

-- 若有反例，可取一个面数极小的三正则反例，且所有面至少有五条边。
def H2 : Prop :=
  let cyc := fun {D : Type} (g : Equiv.Perm D) =>
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))
  let ok := fun (D : Type) (e v f : Equiv.Perm D) =>
    let link := fun x y : D => y = e x ∨ y = v x ∨ y = f x
    let comps : Setoid D := ⟨Relation.EqvGen link, Relation.EqvGen.is_equivalence _⟩
    v * f * e = 1 ∧
    Nat.card D + 2 * Nat.card (Quotient comps) = cyc e + cyc v + cyc f ∧
    ∀ x, ¬ f.SameCycle x (e x)
  let plain := fun {D : Type} (e : Equiv.Perm D) => ∀ x, e (e x) = x ∧ e x ≠ x
  let col := fun {D : Type} (e f : Equiv.Perm D) =>
    ∃ k : D → Fin 4, (∀ x, k (e x) ≠ k x) ∧ ∀ x, k (f x) = k x
  let crit := fun (D : Type) (e v f : Equiv.Perm D) =>
    ok D e v f ∧ plain e ∧ (∀ x, v (v (v x)) = x) ∧ (∀ x, ¬ f.SameCycle x (v x)) ∧
    ¬ col e f ∧ (∀ x, 5 ≤ Function.minimalPeriod f x) ∧
    ∀ (T : Type) [Finite T] (a b c : Equiv.Perm T),
      ok T a b c → plain a → cyc c < cyc f → col a c
  (∃ (D : Type) (_ : Finite D) (e v f : Equiv.Perm D), ok D e v f ∧ ¬ col e f) →
    ∃ (D : Type) (_ : Fintype D) (e v f : Equiv.Perm D), crit D e v f

-- Euler 计数。总转移量非负时，至少有一个面的最终电荷为正。
def H3 : Prop :=
  let cyc := fun {D : Type} (g : Equiv.Perm D) =>
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))
  let ok := fun (D : Type) (e v f : Equiv.Perm D) =>
    let link := fun x y : D => y = e x ∨ y = v x ∨ y = f x
    let comps : Setoid D := ⟨Relation.EqvGen link, Relation.EqvGen.is_equivalence _⟩
    v * f * e = 1 ∧
    Nat.card D + 2 * Nat.card (Quotient comps) = cyc e + cyc v + cyc f ∧
    ∀ x, ¬ f.SameCycle x (e x)
  let plain := fun {D : Type} (e : Equiv.Perm D) => ∀ x, e (e x) = x ∧ e x ≠ x
  ∀ (D : Type) [Fintype D] [Nonempty D] (e v f : Equiv.Perm D),
    ok D e v f → plain e → (∀ x, v (v (v x)) = x) → (∀ x, ¬ f.SameCycle x (v x)) →
    ∀ out : D → ℤ, 0 ≤ ∑ y, out y →
      ∃ z, 0 < 10 * (6 - (Function.minimalPeriod f z : ℤ)) +
        ∑ i ∈ Finset.range (Function.minimalPeriod f z), out ((⇑f)^[i] z)

theorem main : H1 → H2 → H3 → OMA.R_mo_161287_R3.H1 := by
  intro bound minimal pos D inst e v f h
  by_contra hc
  obtain ⟨T,F,a,b,c,ht⟩ := minimal ⟨D,inst,e,v,f,h,hc⟩
  obtain ⟨out,htot,hub⟩ := @bound T F a b c ht
  obtain ⟨hp,he,hv,hf,hnc,_⟩ := ht
  haveI : Nonempty T := by
    by_contra! hem
    exact hnc ⟨fun z => isEmptyElim z, fun z => isEmptyElim z, fun z => isEmptyElim z⟩
  obtain ⟨z,hz⟩ := pos T a b c hp he hv hf out htot
  exact (hub z).not_gt hz

end OMA.R_mo_161287_R3_H1_R1
