import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2
import Mathlib

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1
open IsDedekindDomain NumberField NumberField.InfinitePlace

def H1 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)),
  let F := p.adicCompletion K;
  ∀ [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic],
    let g := nsmulAddMonoidHom (α := W.toAffine.Point) 2;
    Finite g.ker ∧ 4*g.range.index = Nat.card g.ker * Nat.card (Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range)) ∧
  (∀ (K : Type) [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∈ p.asIdeal →
  let F := p.adicCompletion K;
  ∀ a : F, a ≠ 0 → ¬IsSquare a → ∃ H : Subgroup Fˣ, H.index = 2 ∧
    ∀ b : Fˣ, b ∈ H ↔ ∃ x y : F, (b : F) = x^2-a*y^2)

def H2 : Prop :=
  (∀(K:Type)[Field K][NumberField K](S:Finset (HeightOneSpectrum (𝓞 K))) (x y:HeightOneSpectrum (𝓞 K) → K) (n:ℕ) (e:ℝ),0<e→∃a b:(S:Set (HeightOneSpectrum (𝓞 K))).integer K,a≠0∧b≠0∧(∀p∈S,p.valuation K ((a:K)-x p)≤WithZero.exp (-(n:ℤ))∧p.valuation K ((b:K)-y p)≤WithZero.exp (-(n:ℤ)))∧(∀(w:InfinitePlace K) (h:w.IsReal),let f:=embedding_of_isReal h;|f a/f b-1/2| <e∧0<f b)∧Prime a∧Prime (a+b)∧Prime (a-b)∧¬Associated a (a+b)∧¬Associated a (a-b)∧¬Associated (a+b) (a-b)) →
  (∀(K:Type)[Field K][NumberField K](p:HeightOneSpectrum (𝓞 K)),(2:𝓞 K)∈p.asIdeal→let F:=p.adicCompletion K; ∀a:F,a≠0→¬IsSquare a→∃H:Subgroup Fˣ,H.index=2∧∀b:Fˣ,b∈H↔∃x y:F,(b:F)=x^2-a*y^2) →
  (∀(K:Type)[Field K][NumberField K](a b:K),a≠0→b≠0→let f (L:Type)[Field L][Algebra K L]:Prop:=¬ ∃x y z:L,(x≠0 ∨ y≠0 ∨ z≠0)∧algebraMap K L a*x^2+algebraMap K L b*y^2=z^2; ∃(s:Finset (HeightOneSpectrum (𝓞 K))) (t:Finset (InfinitePlace K)),(∀p,p∈s↔f (p.adicCompletion K))∧(∀w,w∈t↔f w.Completion)∧Even (s.card+t.card))

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a : Fin n → K) (e : Fin n → ZMod 2),
  (∀ i, a i ≠ 0) → (∀ s : Finset (Fin n), IsSquare (∏ i ∈ s, a i) → ∑ i ∈ s, e i = 0) →
  ∀ s : Finset (HeightOneSpectrum (𝓞 K)), ∃ p, p ∉ s ∧ ∀ i,
    (IsSquare (algebraMap K (p.adicCompletion K) (a i)) ↔ e i = 0)

def H4 : Prop :=
  (∀(K:Type)[Field K][NumberField K](S:Finset (HeightOneSpectrum (𝓞 K))) (x y:HeightOneSpectrum (𝓞 K) → K) (n:ℕ) (e:ℝ),0<e→∃a b:(S:Set (HeightOneSpectrum (𝓞 K))).integer K,a≠0∧b≠0∧(∀p∈S,p.valuation K ((a:K)-x p)≤WithZero.exp (-(n:ℤ))∧p.valuation K ((b:K)-y p)≤WithZero.exp (-(n:ℤ)))∧(∀(w:InfinitePlace K) (h:w.IsReal),let f:=embedding_of_isReal h;|f a/f b-1/2| <e∧0<f b)∧Prime a∧Prime (a+b)∧Prime (a-b)∧¬Associated a (a+b)∧¬Associated a (a-b)∧¬Associated (a+b) (a-b)) →
  (∀(K:Type)[Field K][NumberField K](a b:K),a≠0→b≠0→let f (L:Type)[Field L][Algebra K L]:Prop:=¬ ∃x y z:L,(x≠0 ∨ y≠0 ∨ z≠0)∧algebraMap K L a*x^2+algebraMap K L b*y^2=z^2; ∃(s:Finset (HeightOneSpectrum (𝓞 K))) (t:Finset (InfinitePlace K)),(∀p,p∈s↔f (p.adicCompletion K))∧(∀w,w∈t↔f w.Completion)∧Even (s.card+t.card)) →
  (∀(K:Type)[Field K][NumberField K](n:ℕ) (a:Fin n → K) (e:Fin n→ZMod 2),(∀i,a i≠0)→(∀s:Finset (Fin n),IsSquare (∏ i∈s,a i)→∑ i∈s,e i=0)→∀s:Finset (HeightOneSpectrum (𝓞 K)),∃p,p∉s∧∀i,(IsSquare (algebraMap K (p.adicCompletion K) (a i))↔e i=0)) →
  (∀(K:Type)[Field K][NumberField K](p:HeightOneSpectrum (𝓞 K)),let F:=p.adicCompletion K; ∀[DecidableEq F](W:WeierstrassCurve F)[W.IsElliptic],let g:=nsmulAddMonoidHom (α:=W.toAffine.Point) 2; Finite g.ker∧4*g.range.index=Nat.card g.ker*Nat.card (Fˣ⧸(powMonoidHom 2:Fˣ →* Fˣ).range)) →
  (∀(K:Type)[Field K][NumberField K](p:HeightOneSpectrum (𝓞 K)),(2:𝓞 K)∈p.asIdeal→let F:=p.adicCompletion K; ∀a:F,a≠0→¬IsSquare a→∃H:Subgroup Fˣ,H.index=2∧∀b:Fˣ,b∈H↔∃x y:F,(b:F)=x^2-a*y^2) →
  ∀(K L:Type)[Field K][NumberField K][Field L][NumberField L][Algebra K L][DecidableEq K][DecidableEq L],Module.finrank K L=2→∃W:WeierstrassCurve K,W.IsElliptic∧Module.finrank ℤ (W.baseChange L).toAffine.Point=Module.finrank ℤ W.toAffine.Point∧0<Module.finrank ℤ W.toAffine.Point

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2.H4 :=
  fun hL hQ hF h hA => h hA (hQ hA hL.2) hF hL.1 hL.2

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H4_R1
