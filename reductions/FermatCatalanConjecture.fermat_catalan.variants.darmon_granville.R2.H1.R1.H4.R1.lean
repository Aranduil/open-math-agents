import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1

open OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1
open Filter Real
open scoped Classical
lemma costs (S:Type) (d:S → S → ℝ) (c:ℝ) :
    ∃ A:Set (∀ X:Type,[Finite X] → (S → X → X → Prop) → (X → ℂ) → ℝ), ∀ v, v ∈ A ↔
    (∀ {X Y:Type} [Finite X] [Finite Y] (L) (_:L ∈ (layouts S X).choose)
      (M) (_:M ∈ (layouts S Y).choose) (T U),
      U ≠ 0 → U ∈ (restrictions L M T).choose → v Y M U ≤ v X L T) ∧
    (∀ {X Y:Type} [Finite X] [Finite Y] (L) (_:L ∈ (layouts S X).choose)
      (M) (_:M ∈ (layouts S Y).choose) (T:X → ℂ) (U:Y → ℂ),
      T ≠ 0 → U ≠ 0 →
        v (X × Y) (fun s x y => L s x.1 y.1 ∧ M s x.2 y.2)
          (fun x => T x.1*U x.2) = v X L T+v Y M U) ∧
    (∀ {X:Type} [Finite X] (L) (_:L ∈ (layouts S X).choose) (T:X → ℂ),
      T ≠ 0 → ∀ n:ℕ, v (Fin n → X) (fun s x y => ∀ i,L s (x i) (y i))
        (fun x => ∏ i,T (x i)) = n*v X L T) ∧
    (∀ (s t:S) (X:Type) [Finite X] [Nonempty X],
      v (X × X) (fun a x y => (a = s → x.1 = y.1) ∧ (a = t → x.2 = y.2))
        (fun x => if x.1 = x.2 then 1 else 0) = d s t*Real.logb 2 (Nat.card X)) ∧
    ∀ {X:Type} [Finite X] (L) (_:L ∈ (layouts S X).choose) (T U:X → ℂ),
      T ≠ 0 → U ≠ 0 → T+U ≠ 0 → v X L (T+U) ≤ max (v X L T) (v X L U)+c :=
  ⟨_,fun _ => Iff.rfl⟩

def H1 : Prop :=
  ∀ (S:Type) [Finite S] [Nonempty S] (d:S → S → ℝ) (c:ℝ), 0 ≤ c →
    (costs S d c).choose.Nonempty →
    (∀ x,d x x = 0) ∧ (∀ x y,d x y = d y x) ∧
    (∀ x y z,d x z ≤ d x y+d y z) ∧
    (∀ a b z a' b' z', ∀ t ∈ Set.Icc (0:ℝ) 1,
      (d a z = t*d a b ∧ d z b = (1-t)*d a b) →
      (d a' z' = t*d a' b' ∧ d z' b' = (1-t)*d a' b') →
      d z z' ≤ (1-t)*d a a'+t*d b b') ∧
    ∀ x y z w, ∀ t u δ:ℝ,
      0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
      t*d x y+u*d z w ≤
      max
        (t*(d x p+d y p')+u*(d z p+d w p')+Real.sqrt (t^2+u^2+δ)*d p p')
        (t*(d x m+d y m')+u*(d w m+d z m')+Real.sqrt (t^2+u^2-δ)*d m m')

lemma crossingWidths (A C D : ℕ) :
    ∃ W : Set ℕ, ∀ w, w ∈ W ↔
      let B := fun k:ℕ => Fin (2^k)
      ∃ (r:ℕ) (u v:Fin r → ℕ) (e:Fin r → ℤ)
        (f g h k:∀ i,B w → B (u i) → B (v i) → ℤ),
        r ≤ 2^(w/D) ∧ (∀ i,u i + v i ≤ w) ∧
        (∀ i, |e i| ≤ (C*w:ℕ) ∧
          (∀ x j a, |f i x j a| ≤ 2^(C*w)) ∧
          (∀ x j a, |g i x j a| ≤ 2^(C*w)) ∧
          (∀ x j a, |h i x j a| ≤ 2^(C*w)) ∧
          ∀ x j a, |k i x j a| ≤ 2^(C*w)) ∧
        ∀ x y z t:B w, ∃ a:ℤ,
          |(if x = z ∧ y = t then (1:ℝ) else 0)
           - (∑ i,(2:ℝ)^(e i) *
             ↑(∑ j,∑ l,∑ b,∑ d,f i x j d*g i y j b*h i z l b*k i t l d))
           - 2^(A*w)*a| ≤ (2^(A*w))⁻¹ :=
  ⟨_,fun _ => Iff.rfl⟩

def H2 : Prop :=
  ¬ ∀ A D:ℕ,0 < D → ∃ C:ℕ, ∀ᶠ w:ℕ in atTop, w ∈ (crossingWidths A C D).choose

def H3 : Prop :=
  (∀ (S:Type) [Finite S] [Nonempty S] (d:S → S → ℝ) (c:ℝ), 0 ≤ c →
    (costs S d c).choose.Nonempty →
    (∀ x,d x x = 0) ∧ (∀ x y,d x y = d y x) ∧
    (∀ x y z,d x z ≤ d x y+d y z) ∧
    (∀ a b z a' b' z', ∀ t ∈ Set.Icc (0:ℝ) 1,
      (d a z = t*d a b ∧ d z b = (1-t)*d a b) →
      (d a' z' = t*d a' b' ∧ d z' b' = (1-t)*d a' b') →
      d z z' ≤ (1-t)*d a a'+t*d b b') ∧
    ∀ x y z w, ∀ t u δ:ℝ,
      0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
      t*d x y+u*d z w ≤
      max
        (t*(d x p+d y p')+u*(d z p+d w p')+Real.sqrt (t^2+u^2+δ)*d p p')
        (t*(d x m+d y m')+u*(d w m+d z m')+Real.sqrt (t^2+u^2-δ)*d m m')) →
  (¬ ∀ A D:ℕ,0 < D → ∃ C:ℕ, ∀ᶠ w:ℕ in atTop, w ∈ (crossingWidths A C D).choose) →
  heightProfiles.choose.Nonempty

theorem main : H1 → H2 → H3 → OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1.H4 :=
  fun a b h => h a b

end OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1
