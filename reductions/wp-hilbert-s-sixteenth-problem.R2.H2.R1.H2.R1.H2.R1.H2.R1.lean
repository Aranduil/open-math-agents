import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[5] wrapped on R_A. -/
section
variable [_ca : H16CutA]
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Continuation
private theorem zero_on_interval : ∀ {B : Type} [inst : NormedAddCommGroup B] [inst_1 : NormedSpace Real B] {I : Set Real} {g : Real → B},IsPreconnected I → Membership.mem Filter.atTop I → AnalyticOnNhd Real g I → Filter.Eventually (fun (t : Real) => Eq (g t) (0 : B)) Filter.atTop → EqOn g (fun (x : Real) => (0 : B)) I := @H16CutA.t8 _ca
end Hilbert16.Continuation
namespace Hilbert16.Defects
private theorem abs_difference_le : ∀ {f f' : Real → Real} {u v C : Real},LE.le u v → (∀ (x : Real),Membership.mem (Icc u v) x → HasDerivAt f (f' x) x) → (∀ (x : Real),Membership.mem (Icc u v) x → LE.le (abs (f' x)) C) → LE.le (abs (HSub.hSub (f v) (f u))) (HMul.hMul C (HSub.hSub v u)) := @H16CutA.t13 _ca
private theorem exponent_pos : ∀ (M c ρ : Real),LT.lt (0 : Real) (exponent M c ρ) := @H16CutA.t16 _ca
private theorem poly_exp : ∀ (C : Real) (N : Nat) {a : Real},LT.lt (0 : Real) a → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x N)) (Real.exp (HMul.hMul a x))) Filter.atTop := @H16CutA.t17 _ca
end Hilbert16.Defects
namespace Hilbert16.Defects.Rate
private theorem mono : ∀ {S : Set Real} (g : Defects.Rate S),Convex Real S → MonotoneOn (val g) S := @H16CutA.t11 _ca
end Hilbert16.Defects.Rate
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Scales
private theorem generated_first : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {P : Type} {I : Type} [inst : Fintype P] [inst_1 : Fintype I] (A : Flags.Generated.Generators n P I) {F : P → Flags.Generated.Space (Elimination.Box.Y B) I Real → Real} (T : Flags.Generated.Expansion (Elimination.Box.b B) F),Ne (Flags.Generated.Expansion.array T A) (0 : Flags.Series n (Flags.AnalyticGerm Real Real (Elimination.Box.b B))) → Nonempty (First D (generated D A F)) := @H16CutA.t130 _ca
end Hilbert16.Elimination.Scales
namespace Hilbert16.Expansion.Chart
private theorem root_zero : ∀ {ι : Type} {A : Type} [inst : Zero A] (C : Expansion.Chart ι A),AllOrders C → ∀ {i : ι},ZeroAt C i → ∀ (S : Maximum.Setting),DifferentiableOn Complex (Maximum.Setting.G S) (Maximum.Setting.Ω S) → Eq (Maximum.Setting.q S) (0 : Nat) → IsPreconnected (Maximum.Setting.Ω S) → Filter.Eventually (fun (u : Real) => And (Eq (Maximum.Setting.G S (Complex.ofReal u)) (Expansion.Level.G (level C i) (Complex.ofReal u))) (LE.le (Complex.re (Maximum.Setting.L S (Complex.ofReal u))) (HAdd.hAdd (Expansion.Level.scale (level C i) u) (1 : Real)))) Filter.atTop → ∀ {a : Real},LE.le (0 : Real) a → (∀ (w : Complex),Membership.mem (frontier (Maximum.Setting.Ω S)) w → LE.le (Complex.re (Maximum.Setting.L S w)) a) → (Exists fun (z : Complex) => And (Membership.mem (Maximum.Setting.Ω S) z) (LT.lt a (Complex.re (Maximum.Setting.L S z)))) → EqOn (Maximum.Setting.G S) (fun (x : Complex) => (0 : Complex)) (Maximum.Setting.Ω S) := @H16CutA.t153 _ca
end Hilbert16.Expansion.Chart
namespace Hilbert16.Flags
private theorem correction_lower : ∀ {z : Complex},LT.lt (0 : Real) (Complex.re z) → LE.le (abs (Complex.im z)) (HDiv.hDiv Real.pi (2 : Real)) → ∀ {K : Real},LE.le (2 : Real) K → LE.le (HMul.hMul (2 : Real) K) (Norm.norm z) → LE.le (HDiv.hDiv (Norm.norm (Complex.exp z)) (HMul.hMul (2 : Real) (HPow.hPow (Norm.norm z) (HAdd.hAdd K (1 : Real))))) (Complex.re (correction K z)) := @H16CutA.t405 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Exponent
private theorem cons_add : ∀ {n : Nat} (a b : Real) (x y : Flags.Exponent n),Eq (cons (HAdd.hAdd a b) (HAdd.hAdd x y)) (HAdd.hAdd (cons a x) (cons b y)) := @H16CutA.t164 _ca
end Hilbert16.Flags.Exponent
namespace Hilbert16.Flags.Frame.Decided
private theorem heightOrder : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α},Flags.Frame.Decided f l → Flags.Frame.HeightOrder f l := @H16CutA.t165 _ca
end Hilbert16.Flags.Frame.Decided
namespace Hilbert16.Flags.Generated
private theorem exists_expansion : ∀ {K : Type} {E : Type} {P : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [Fintype P] [inst_4 : Fintype I] [DecidableEq I] {b : E} {F : P → Space E I K → K},(∀ (p : P),AnalyticAt K (F p) (Prod.mk (b) ((0 : I → K)))) → Nonempty (Expansion b F) := @H16CutA.t189 _ca
private theorem factor_pos : ∀ {I : Type} [inst : Fintype I],LT.lt (0 : Real) (factor I) := @H16CutA.t191 _ca
private theorem origin_majorant : ∀ {K : Type} {E : Type} [inst : NontriviallyNormedField K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] (p : FormalMultilinearSeries K E K) {r s : NNReal},LT.lt (HAdd.hAdd (ENNReal.ofNNReal r) (ENNReal.ofNNReal s)) (FormalMultilinearSeries.radius p) → Exists fun (C : Real) => And (LE.le (0 : Real) C) (∀ (x : E),LE.le (NNNorm.nnnorm x) r → ∀ (k : Nat),LE.le (HMul.hMul (Norm.norm (FormalMultilinearSeries.changeOrigin p x k)) (HPow.hPow (NNReal.toReal s) k)) C) := @H16CutA.t192 _ca
private theorem sum_basis : ∀ {K : Type} {E : Type} {I : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype I] [inst_4 : DecidableEq I] (u : I → K),Eq (Finset.sum Finset.univ fun (i : I) => HSMul.hSMul (u i) (basisTerm i)) (Prod.mk ((0 : E)) (u)) := @H16CutA.t193 _ca
private theorem tuple_majorant : ∀ {I : Type} [inst : Fintype I] (C : Real),LE.le (0 : Real) C → Summable fun (u : Tuple I) => HDiv.hDiv C (HPow.hPow (factor I) (Sigma.fst u)) := @H16CutA.t194 _ca
private theorem word_majorant : ∀ {I : Type} [inst : Fintype I] (C : Real),LE.le (0 : Real) C → Summable fun (w : List I) => HDiv.hDiv C (HPow.hPow (factor I) (List.length w)) := @H16CutA.t195 _ca
end Hilbert16.Flags.Generated
namespace Hilbert16.Flags.Generated.Expansion
private theorem vanishes : ∀ {K : Type} {E : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace K E] [inst_3 : Fintype P] [inst_4 : Fintype I] {n : Nat} {b : E} {F : P → Flags.Generated.Space E I K → K} (T : Flags.Generated.Expansion b F) (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) [NormedSpace Real E],Eq (array T A) (0 : Flags.Series n (Flags.AnalyticGerm K K b)) → ∀ {y : E} {t : α},Membership.mem (Metric.ball b (radius T)) y → LE.le (Norm.norm (Flags.Generated.Generators.inputs A χ t)) (radius T) → Eq (Flags.Generated.Generators.read A χ F y t) (0 : K) := @H16CutA.t181 _ca
end Hilbert16.Flags.Generated.Expansion
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Fixed
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Flags.Layout.ShapeGeometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t319 _ca
private theorem phase_even : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.ShapeGeometry L a b i B C A K ε → ∀ {u v : Real},LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → Eq (Flags.Layout.phase L a b i u (abs v)) (abs (Flags.Layout.phase L a b i u v)) := @H16CutA.t322 _ca
end Hilbert16.Flags.Layout.ShapeGeometry
namespace Hilbert16.Flags.Series
@[simp] private theorem child_add : ∀ {n : Nat} {R : Type} [inst : CommRing R] (x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R) (a : Real),Eq (child (HAdd.hAdd x y) a) (HAdd.hAdd (child x a) (child y a)) := @H16CutA.t374 _ca
@[simp] private theorem child_assemble : ∀ {n : Nat} {R : Type} [inst : CommRing R] (f : Real → Flags.Series n R) (hf : Flags.LeftFinite (Function.support f)) (a : Real),Eq (child (assemble f hf) a) (f a) := @H16CutA.t375 _ca
private theorem child_ext : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R},(∀ (a : Real),Eq (child x a) (child y a)) → Eq x y := @H16CutA.t376 _ca
private theorem child_mul : ∀ {n : Nat} {R : Type} [inst : CommRing R] (x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R) (a : Real),Eq (child (HMul.hMul x y) a) (Finset.sum (childPairs x y a) fun (p : Prod Real Real) => HMul.hMul (child x (Prod.fst p)) (child y (Prod.snd p))) := @H16CutA.t377 _ca
private theorem coeff_mul : ∀ {n : Nat} {R : Type} [inst : CommRing R] (x y : Flags.Series n R) (a : Flags.Exponent n),Eq (coeff (HMul.hMul x y) a) (Finset.sum (pairs x y a) fun (p : Prod (Flags.Exponent n) (Flags.Exponent n)) => HMul.hMul (coeff x (Prod.fst p)) (coeff y (Prod.snd p))) := @H16CutA.t378 _ca
@[simp] private theorem coeff_shift : ∀ {n : Nat} {R : Type} [inst : CommRing R] (ν : Flags.Exponent n) (x : Flags.Series n R) (a : Flags.Exponent n),Eq (coeff (shift ν x) a) (coeff x (HAdd.hAdd ν a)) := @H16CutA.t379 _ca
private theorem coeff_sum : ∀ {n : Nat} {R : Type} [inst : CommRing R] {ι : Type} (I : Finset ι) (x : ι → Flags.Series n R) (a : Flags.Exponent n),Eq (coeff (Finset.sum I fun (i : ι) => x i) a) (Finset.sum I fun (i : ι) => coeff (x i) a) := @H16CutA.t380 _ca
private theorem mem_childPairs : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x y : Flags.Series (HAdd.hAdd n (1 : Nat)) R} {a : Real} {p : Prod Real Real},Iff (Membership.mem (childPairs x y a) p) (And (Membership.mem (children x) (Prod.fst p)) (And (Membership.mem (children y) (Prod.snd p)) (Eq (HAdd.hAdd (Prod.fst p) (Prod.snd p)) a))) := @H16CutA.t381 _ca
private theorem mem_pairs : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x y : Flags.Series n R} {a : Flags.Exponent n} {p : Prod (Flags.Exponent n) (Flags.Exponent n)},Iff (Membership.mem (pairs x y a) p) (And (Ne (coeff x (Prod.fst p)) (0 : R)) (And (Ne (coeff y (Prod.snd p)) (0 : R)) (Eq (HAdd.hAdd (Prod.fst p) (Prod.snd p)) a))) := @H16CutA.t382 _ca
end Hilbert16.Flags.Series
namespace Hilbert16.Flags.Series.Nonnegative
private theorem negative_child : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x : Flags.Series (HAdd.hAdd n (1 : Nat)) R},Flags.Series.Nonnegative x → ∀ {a : Real},LT.lt a (0 : Real) → Eq (Flags.Series.child x a) (0 : Flags.Series n R) := @H16CutA.t372 _ca
private theorem zero_child : ∀ {n : Nat} {R : Type} [inst : CommRing R] {x : Flags.Series (HAdd.hAdd n (1 : Nat)) R},Flags.Series.Nonnegative x → Flags.Series.Nonnegative (Flags.Series.child x (0 : Real)) := @H16CutA.t373 _ca
end Hilbert16.Flags.Series.Nonnegative
namespace Hilbert16.Flags.Spectrum
private theorem coeff_mul : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x y : Flags.Series n R},On S x → On S y → ∀ (a : Flags.Exponent n),Eq (Flags.Series.coeff (HMul.hMul x y) a) (Finset.sum (splits S a) fun (p : Prod (Flags.Exponent n) (Flags.Exponent n)) => HMul.hMul (Flags.Series.coeff x (Prod.fst p)) (Flags.Series.coeff y (Prod.snd p))) := @H16CutA.t384 _ca
private theorem increment_of_zero : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x : Flags.Series n R},On S x → Eq (Flags.Series.coeff x (0 : Flags.Exponent n)) (0 : R) → Increment S x := @H16CutA.t385 _ca
private theorem mem_words : ∀ {n : Nat} {I : Type} (S : Flags.Spectrum n) [inst : Finite I] {w : List I} {a : Flags.Exponent n},Iff (Membership.mem (words S I a) w) (permits S w a) := @H16CutA.t386 _ca
private theorem mul_increment : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x y : Flags.Series n R},Increment S x → On S y → Increment S (HMul.hMul x y) := @H16CutA.t387 _ca
private theorem on_mul : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x y : Flags.Series n R},On S x → On S y → On S (HMul.hMul x y) := @H16CutA.t389 _ca
private theorem on_nonnegative : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) {x : Flags.Series n R},On S x → Flags.Series.Nonnegative x := @H16CutA.t390 _ca
private theorem on_single : ∀ {n : Nat} {R : Type} [inst : CommRing R] (S : Flags.Spectrum n) (r : R),On S (Flags.Series.single (0 : Flags.Exponent n) r) := @H16CutA.t391 _ca
end Hilbert16.Flags.Spectrum
namespace Hilbert16.Gluing
private theorem dbar_add : ∀ {f g : Complex → Complex} {z : Complex},DifferentiableAt Real f z → DifferentiableAt Real g z → Eq (CauchyGreen.dbar (fun (v : Complex) => HAdd.hAdd (f v) (g v)) z) (HAdd.hAdd (CauchyGreen.dbar f z) (CauchyGreen.dbar g z)) := @H16CutA.t430 _ca
private theorem dbar_congr : ∀ {f g : Complex → Complex} {z : Complex},Filter.EventuallyEq (nhds z) f g → Eq (CauchyGreen.dbar f z) (CauchyGreen.dbar g z) := @H16CutA.t431 _ca
private theorem eventually_far : ∀ {O : Set Complex} {P : Complex → Prop},Iff (Filter.Eventually (fun (z : Complex) => P z) (far O)) (Exists fun (b : Real) => ∀ (z : Complex),Membership.mem O z → LE.le b (Complex.re z) → P z) := @H16CutA.t434 _ca
end Hilbert16.Gluing
namespace Hilbert16.Gluing.Grows
private theorem weaken : ∀ {X : Type} {l : Filter X} {D : Gluing.Terms X} {c d : Real},Gluing.Grows l D → LT.lt d c → ∀ (B : Real),Filter.Eventually (fun (x : X) => LE.le (HMul.hMul B (Gluing.envelope D c x)) (Gluing.envelope D d x)) l := @H16CutA.t427 _ca
end Hilbert16.Gluing.Grows
namespace Hilbert16.Gluing.JunctionAt
private theorem formula : ∀ {z : Complex} {χ Z G S : Complex → Complex},Gluing.JunctionAt χ Z G S z → And (ContDiffAt Real (1 : WithTop ENat) (Gluing.glue χ Z G S) z) (Eq (CauchyGreen.dbar (Gluing.glue χ Z G S) z) (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HMul.hMul (HMul.hMul (χ z) (Complex.exp (Z z))) (CauchyGreen.dbar G z)) (HMul.hMul (HMul.hMul (HMul.hMul (χ z) (Complex.exp (Z z))) (G z)) (CauchyGreen.dbar Z z))) (HMul.hMul (HSub.hSub (1 : Complex) (χ z)) (CauchyGreen.dbar S z))) (HMul.hMul (CauchyGreen.dbar χ z) (HSub.hSub (HMul.hMul (Complex.exp (Z z)) (G z)) (S z))))) := @H16CutA.t428 _ca
end Hilbert16.Gluing.JunctionAt
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
section -- module Hilbert16.Flags.JetWords
noncomputable section
open Set Function Metric Filter Topology
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E I : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype I] [DecidableEq I] (f : Space E I K → K)
public def jetTuple (u : Tuple I) (y : E) :=
  iteratedFDeriv K u.1 f (y,0) (fun j => basisTerm (u.2 j)) / (u.1.factorial : K)
public def jetWord (w : List I) := jetTuple f (List.equivSigmaTuple w)
theorem analytic_jetTuple (u : Tuple I) {y : E} (h : AnalyticAt K f (y,0)) :
    AnalyticAt K (jetTuple f u) y := by
  have hd : ContDiffAt K ⊤ (iteratedFDeriv K u.1 f) (y,0) :=
    (h.contDiffAt (n := ⊤)).iteratedFDeriv_right le_top
  have he := hd.analyticAt.comp (f := fun y => (y,0)) (analyticAt_id.prod analyticAt_const)
  exact (((ContinuousMultilinearMap.apply K (fun _ => Space E I K) K
    (fun j => basisTerm (u.2 j))).analyticAt _).comp he).div_const
public def jetTerm (u : Tuple I) (y : E) (z : I → K) := jetTuple f u y * ∏ j, z (u.2 j)
theorem jetTerm_le {y : E} {z : I → K} {r : ℝ} (h : ‖z‖ ≤ r) (u : Tuple I) :
    ‖jetTerm f u y z‖ ≤ ‖jetTuple f u y‖ * r^u.1 := by
  rw [jetTerm,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin u.1, r := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => (norm_le_pi_norm z (u.2 j)).trans h)
    _ = _ := by simp
variable {f} {p : FormalMultilinearSeries K (Space E I K) K} {a y : E} {r : ℝ≥0∞}
theorem jetTuple_le (hp : HasFPowerSeriesOnBall f p (y,0) r) (u : Tuple I) :
    ‖jetTuple f u y‖ ≤ ‖p u.1‖ := by
  rw [jetTuple,norm_div,RCLike.norm_natCast,div_le_iff₀ (by positivity),
    hp.iteratedFDeriv_eq_sum_of_completeSpace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin u.1), ‖p u.1‖ := Finset.sum_le_sum fun σ _ => by
      simpa only [norm_basis,Finset.prod_const_one,mul_one] using
        (p u.1).le_opNorm (fun j => basisTerm (u.2 (σ j)))
    _ = _ := by simp [Fintype.card_perm,mul_comm]
theorem jet_sum (hp : HasFPowerSeriesOnBall f p (y,0) r) (m : ℕ) (z : I → K) :
    ∑ v : Fin m → I, jetTerm f ⟨m,v⟩ y z = p m (fun _ => (0,z)) := by
  have he : iteratedFDeriv K m f (y,0) (fun _ => (0,z)) =
      (m.factorial:K) * p m (fun _ => (0,z)) := by
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
    simp [Fintype.card_perm,nsmul_eq_mul]
  have hn : (m.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_div_cancel_left₀ (p m (fun _ => (0,z))) hn,← he,← sum_basis z,
    ContinuousMultilinearMap.map_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul]
  dsimp [jetTerm,jetTuple]
  ring
theorem exists_jetWords (hf : AnalyticAt K f (a,0)) :
    ∃ T : WordExpansion a f, T.coeff = jetWord f := by
  obtain ⟨p,t,hp⟩ := hf
  obtain ⟨r,hr,h₁⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hp.r_pos
  rw [zero_add] at h₁
  obtain ⟨s,hs,h₂⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp h₁
  obtain ⟨C,hC,hM⟩ := origin_majorant p (h₂.trans_le hp.r_le)
  have hfac := factor_pos (I := I)
  let q : ℝ := s / factor I
  have hq : 0 < q := div_pos hs hfac
  have hqs : q ≤ s := div_le_self s.coe_nonneg (by unfold factor; simp)
  let e : List I ≃ Tuple I := List.equivSigmaTuple
  have ht (y) (hy : y ∈ ball a (r:ℝ)) : ‖loc (I := I) (K := K) a y‖₊ ≤ r := by
    apply NNReal.coe_le_coe.mp
    simpa [loc,dist_eq_norm] using (mem_ball.mp hy).le
  have ha (y) (hy : y ∈ ball a (r:ℝ)) : HasFPowerSeriesOnBall f (p.changeOrigin (loc a y))
      (y,0) (t - ‖loc (I := I) (K := K) a y‖₊) := by
    have hh := hp.changeOrigin ((ENNReal.coe_le_coe.mpr (ht y hy)).trans_lt h₁)
    rwa [show (a,0) + loc a y = (y,(0:I → K)) from by simp [loc]] at hh
  have hb (y) (hy : y ∈ ball a (r:ℝ)) (u : Tuple I) :
      ‖jetTuple f u y‖ * q^u.1 ≤ C / factor I ^ u.1 := by
    rw [show q = (s:ℝ) / factor I from rfl,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (jetTuple_le (ha y hy) u)
      (pow_nonneg s.coe_nonneg _)).trans (hM _ (ht y hy) _)) (pow_nonneg hfac.le _)
  refine ⟨⟨r,hr,q,hq,jetWord f,fun w => C / factor I ^ w.length,?_,word_majorant C hC,
    fun y hy w => hb y hy (e w),?_⟩,rfl⟩
  · exact fun w y hy => analytic_jetTuple f _ (ha y hy).analyticAt
  intro y hy z hz
  have hterm : ((0:E),z) ∈ eball 0 (t - ‖loc (I := I) (K := K) a y‖₊) := by
    have he : (‖z‖₊ : ℝ≥0∞) ≤ s := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hz.trans hqs))
    rw [mem_eball,edist_eq_enorm_sub,sub_zero,enorm_eq_nnnorm,lt_tsub_iff_right,add_comm]
    simpa using (add_le_add (ENNReal.coe_le_coe.mpr (ht y hy)) he).trans_lt h₂
  have hh := (ha y hy).hasSum hterm
  rw [show (y,0) + (0,z) = (y,z) from by simp] at hh
  have hsum : HasSum (fun u => jetTerm f u y z) (f (y,z)) := by
    refine hh.sigma_of_hasSum ?_ ((tuple_majorant C hC).of_norm_bounded
      (fun u => (jetTerm_le f hz u).trans (hb y hy u)))
    intro m
    rw [← jet_sum (ha y hy)]
    exact hasSum_fintype _
  apply e.symm.hasSum_iff.mp
  have he (u : Tuple I) : ((e.symm u).map z).prod = ∏ j, z (u.2 j) := by
    change ((List.ofFn u.2).map z).prod = _
    rw [List.map_ofFn,List.prod_ofFn]; rfl
  simpa only [Function.comp_def,jetWord,show List.equivSigmaTuple = e from rfl,
    Equiv.apply_symm_apply,he,jetTerm] using hsum
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.JetWords
section -- module Hilbert16.Flags.JetExpansion
noncomputable section
open Set Function Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
open Exponent
variable {K E P I α : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {b : E} {F : P → Space E I K → K} {n : ℕ}
theorem exists_jetExpansion [DecidableEq I] (hf : ∀ p, AnalyticAt K (F p) (b,0)) :
    ∃ T : Expansion b F, ∀ u, T.raw u = jetWord (F u.1) u.2 := by
  choose T hT using fun p => exists_jetWords (hf p)
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p : P, δ ≤ (T p).radius ∧ δ ≤ (T p).span :=
    eventually_all.mpr fun p =>
      ((eventually_le_nhds (T p).radius_pos).and (eventually_le_nhds (T p).span_pos)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hb⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact ⟨⟨T,δ,hδ,fun p => (hb p).1,fun p => (hb p).2⟩,fun u => congrFun (hT u.1) u.2⟩
namespace Generators
variable (A : Generators (n+1) P I)
public def fn (F : P → Space E I K → K) (h : ℝ) (u : ↥(A.pieces h)) :=
  jetWord (A.mixed F u.val.1) u.val.2
theorem fn_analytic (hf : ∀ p, AnalyticAt K (F p) (b,0)) (h : ℝ) (u : ↥(A.pieces h)) :
    AnalyticAt K (A.fn F h u) (b,0) :=
  analytic_jetTuple _ _ (A.mixed_analytic hf _)
theorem exists_jetHead (hf : ∀ p, AnalyticAt K (F p) (b,0)) :
    ∃ H : HeadExpansion A b F, H.fn = A.fn F := by
  obtain ⟨T,hT⟩ := exists_jetExpansion (A.mixed_analytic hf)
  refine ⟨⟨T⟩,funext fun h => funext fun u => ?_⟩
  simpa only [fn,HeadExpansion.fn] using hT u.val
public def term (χ : Character (n+1) α K) (F : P → Space E I K → K) (h : ℝ) (y : E) (t : α) :=
  χ (.ofAdd (cons h 0)) t * (A.child h).read (remaining χ) (A.fn F h) y t
public def truncate (χ : Character (n+1) α K) (F : P → Space E I K → K) (r : ℝ) (y : E) (t : α) :=
  ∑ h ∈ A.cut r, A.term χ F h y t
theorem transition (χ : Character (n+1) α K) {l : Filter α} {ord : α → E}
    (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (hf : ∀ p, AnalyticAt K (F p) (b,0)) (ho : Tendsto ord l (𝓝 b))
    (r : ℝ) (e : Exponent (n+1)) (he : head e ≤ r) :
    Tendsto (fun t => χ (.ofAdd (-e)) t * (A.read χ F (ord t) t - A.truncate χ F r (ord t) t))
      l (𝓝 0) := by
  obtain ⟨H,hH⟩ := A.exists_jetHead hf
  simpa only [truncate,term,HeadExpansion.truncate,HeadExpansion.term,HeadExpansion.child,hH] using
    H.transition χ hχ (mem_ball_self H.terms.pos) ho r e he
end Generators
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.JetExpansion
section -- module Hilbert16.Transfer.Gevrey.Truncate
noncomputable section
namespace Hilbert16.Transfer.Gevrey
open Set Filter Topology
open Real (smoothTransition)
variable {v : ℝ} {a : ℕ → ℂ} {n m j : ℕ}
public def sum (a : ℕ → ℂ) (n : ℕ) := ∑ j ∈ Finset.range n, a j
lemma sum_zero (a : ℕ → ℂ) : sum a 0 = 0 := rfl
lemma sum_succ (a : ℕ → ℂ) (n : ℕ) : sum a (n+1) = sum a n + a n :=
  Finset.sum_range_succ a n
lemma sum_congr {b : ℕ → ℂ} (h : ∀ j < n, a j = b j) : sum a n = sum b n :=
  Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)
lemma sum_extend (hm : m ≤ n) (hz : ∀ j, m ≤ j → j < n → a j = 0) : sum a m = sum a n :=
  Finset.sum_subset (Finset.range_mono hm) fun j h hn => hz j
    (le_of_not_gt fun h => hn (Finset.mem_range.mpr h)) (Finset.mem_range.mp h)
public def gate (v : ℝ) (j : ℕ) : ℂ := smoothTransition (v-j)
lemma gate_zero (h : v ≤ j) : gate v j = 0 := by
  rw [gate,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),Complex.ofReal_zero]
lemma gate_one (h : (j:ℝ)+1 ≤ v) : gate v j = 1 := by
  rw [gate,smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one]
lemma gate_bound (v j) : ‖gate v j‖ ≤ 1 := by
  rw [gate,Complex.norm_real,Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _
public def enabled (v : ℝ) (a : ℕ → ℂ) (j : ℕ) := gate v j * a j
lemma enabled_bound (v a j) : ‖enabled v a j‖ ≤ ‖a j‖ := by
  rw [enabled,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (gate_bound _ _)
public def truncate (v : ℝ) (a : ℕ → ℂ) := sum (enabled v a) ⌈v⌉₊
lemma truncate_eq (hv : v ≤ n) : truncate v a = sum (enabled v a) n := by
  refine sum_extend (Nat.ceil_le.mpr hv) fun j hj _ => ?_
  have hh := (Nat.le_ceil v).trans (Nat.cast_le.mpr hj)
  rw [enabled,gate_zero hh,zero_mul]
lemma prefix_eq (hv : (m:ℝ) ≤ v) : sum (enabled v a) m = sum a m := by
  refine sum_congr fun j hj => ?_
  have hh : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  rw [enabled,gate_one (hh.trans hv),one_mul]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → ℝ} {A : ℕ → E → ℂ} {x : E}
public def realize (V : E → ℝ) (A : ℕ → E → ℂ) (x : E) := truncate (V x) (fun j => A j x)
omit [NormedSpace ℝ E] in
lemma realize_eq (hv : ContinuousAt V x) (hx : V x < n) :
    realize V A =ᶠ[𝓝 x] fun z => ∑ j ∈ Finset.range n, gate (V z) j * A j z :=
  (hv.eventually (eventually_lt_nhds hx)).mono fun _ hz => truncate_eq hz.le
lemma gate_smooth {N : ℕ∞} (hv : ContDiffAt ℝ N V x) (j) :
    ContDiffAt ℝ N (fun z => gate (V z) j) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (smoothTransition.contDiff.contDiffAt.comp x (hv.sub contDiffAt_const))
lemma smooth {N : ℕ∞} (hv : ContDiffAt ℝ N V x) (hx : V x < n)
    (ha : ∀ j < n, ContDiffAt ℝ N (A j) x) : ContDiffAt ℝ N (realize V A) x :=
  (ContDiffAt.sum fun j hj => (gate_smooth hv j).mul (ha j (Finset.mem_range.mp hj))).congr_of_eventuallyEq
    (realize_eq hv.continuousAt hx)
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.Truncate
section -- module Hilbert16.Transfer.Gevrey.Bounds
noncomputable section
namespace Hilbert16.Transfer.Gevrey
open Set Filter Topology
open Real (smoothTransition)
variable {v C h : ℝ} {a : ℕ → ℂ} {n m j : ℕ}
public def major (C h : ℝ) (j : ℕ) := C * h^j * j.factorial
lemma major_nonneg (hC : 0 ≤ C) (hh : 0 ≤ h) (j) : 0 ≤ major C h j := by unfold major; positivity
lemma major_succ (C h : ℝ) (j) : major C h (j+1) = major C h j * (h*(j+1)) := by
  simp only [major,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring
lemma shrink (hC : 0 ≤ C) (hh : 0 ≤ h) (hn : h*n ≤ 1/2) (hj : j < n) :
    major C h (j+1) ≤ major C h j / 2 := by
  have ht : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  rw [major_succ,div_eq_mul_inv,← one_div]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht hh).trans hn) (major_nonneg hC hh j)
lemma geometric (hC : 0 ≤ C) (hh : 0 ≤ h) (hn : h*n ≤ 1/2) (hj : j ≤ n) :
    major C h j ≤ C * Real.exp (-(j:ℝ)/2) := by
  induction j with
  | zero => simp [major]
  | succ j ih =>
    have h' : j < n := hj
    have he : (1:ℝ)/2 ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
    calc
      _ ≤ major C h j / 2 := shrink hC hh hn h'
      _ ≤ (C * Real.exp (-(j:ℝ)/2)) * Real.exp (-1/2) := by
        rw [div_eq_mul_inv,← one_div]
        exact mul_le_mul (ih h'.le) he (by norm_num) (by positivity)
      _ = _ := by rw [mul_assoc,← Real.exp_add,Nat.cast_succ]; congr 2; ring
lemma tail (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : m ≤ n) (hn : h*n ≤ 1/2)
    (ha : ∀ j, m ≤ j → j < n → ‖a j‖ ≤ major C h j) : ‖sum a n - sum a m‖ ≤ 2 * major C h m := by
  have h' (k) (hk : m ≤ k) (hk' : k ≤ n) :
      ‖sum a k - sum a m‖ ≤ 2*major C h m - 2*major C h k := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hl : k < n := hk'
      rw [sum_succ,add_sub_right_comm]
      linarith [norm_add_le (sum a k-sum a m) (a k),ih hl.le,ha _ hk hl,shrink hC hh hn hl]
  linarith [h' _ hm le_rfl,major_nonneg hC hh n]
theorem fixed_order (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : (m:ℝ) ≤ v) (hn : v ≤ n) (hv : h*n ≤ 1/2)
    (ha : ∀ j, m ≤ j → j < n → ‖a j‖ ≤ major C h j) :
    ‖truncate v a - sum a m‖ ≤ 2 * major C h m := by
  rw [truncate_eq hn,← prefix_eq (a := a) hm]
  exact tail hC hh (Nat.cast_le.mp (hm.trans hn)) hv fun j hj hj' =>
    (enabled_bound _ _ _).trans (ha _ hj hj')
theorem norm_le (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : 0 ≤ v) (hn : v ≤ n) (hv : h*n ≤ 1/2)
    (ha : ∀ j < n, ‖a j‖ ≤ major C h j) : ‖truncate v a‖ ≤ 2*C := by
  simpa [sum_zero,major] using fixed_order (m := 0) hC hh (by simpa) hn hv (fun j _ hj => ha j hj)
/-- Freeze the order at any j between m and n. The smooth and
frozen expressions have exactly the same terms below m. -/
theorem frozen (hC : 0 ≤ C) (hh : 0 ≤ h) (hm : (m:ℝ) ≤ v) (hn : v ≤ n) (hv : h*n ≤ 1/2)
    (hj : m ≤ j) (hj' : j ≤ n) (ha : ∀ k, m ≤ k → k < n → ‖a k‖ ≤ major C h k) :
    ‖truncate v a - sum a j‖ ≤ 4*C * Real.exp (-(m:ℝ)/2) := by
  have h₁ := fixed_order hC hh hm hn hv ha
  have ht := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj') hh).trans hv
  have h₂ := tail hC hh hj ht fun k hk hk' => ha k hk (hk'.trans_le hj')
  have h₃ := geometric hC hh hv (hj.trans hj')
  have h₄ := dist_triangle (truncate v a) (sum a m) (sum a j)
  rw [dist_comm (sum a m),dist_eq_norm,dist_eq_norm,dist_eq_norm] at h₄
  linarith
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.Bounds
section -- module Hilbert16.Transfer.Gevrey.Defect
noncomputable section
namespace Hilbert16.Transfer.Gevrey
open Set Filter Topology
open Real (smoothTransition)
open Complex CauchyGreen Gluing
variable {V : ℂ → ℝ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C h : ℝ} {j m n : ℕ}
private lemma derivative_bound : ∃ K ≥ (0:ℝ), ∀ t, |deriv smoothTransition t| ≤ K := by
  have hc := ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max 0 K,le_max_left _ _,fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (hK (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  have hh : ∃ c, smoothTransition =ᶠ[𝓝 t] fun _ => c := by
    rcases not_and_or.mp ht with h | h
    · exact ⟨0,(eventually_lt_nhds (lt_of_not_ge h)).mono fun _ hu => smoothTransition.zero_of_nonpos hu.le⟩
    exact ⟨1,(eventually_gt_nhds (lt_of_not_ge h)).mono fun _ hu => smoothTransition.one_of_one_le hu.le⟩
  obtain ⟨c,hc⟩ := hh
  rw [hc.deriv_eq,deriv_const,abs_zero]
  exact le_max_left _ _
lemma dbar_gate (hv : DifferentiableAt ℝ V z) (j : ℕ) :
    dbar (fun x => gate (V x) j) z =
      ((deriv smoothTransition (V z-j):ℝ):ℂ) * dbar (fun x => (V x:ℂ)) z := by
  have hr := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (V z-j)).hasDerivAt
  have ha := (ofRealCLM.hasFDerivAt.comp z (hr.comp_hasFDerivAt z (hv.hasFDerivAt.sub_const (j:ℝ)))).fderiv
  have hb := (ofRealCLM.hasFDerivAt.comp z hv.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => gate (V x) j) z = _ at ha
  change fderiv ℝ (fun x => (V x:ℂ)) z = _ at hb
  unfold dbar
  rw [ha,hb]
  let d := deriv smoothTransition (V z-j)
  change ((d*fderiv ℝ V z 1:ℝ) + I*(d*fderiv ℝ V z I:ℝ))/2 =
    (d:ℂ)*(((fderiv ℝ V z 1:ℝ) + I*(fderiv ℝ V z I:ℝ))/2)
  push_cast
  ring
lemma dbar_gate_inactive (hv : ContinuousAt V z) (hj : (j:ℝ)+1 < V z) :
    dbar (fun x => gate (V x) j) z = 0 := by
  have he : (fun x => gate (V x) j) =ᶠ[𝓝 z] fun _ => 1 :=
    (hv.eventually (eventually_gt_nhds hj)).mono fun _ h => gate_one h.le
  exact (dbar_congr he).trans (dbar_eq_zero (differentiableAt_const _))
lemma dbar_sum (hd : ∀ j < n, DifferentiableAt ℝ (A j) z) :
    dbar (fun x => sum (fun j => A j x) n) z = sum (fun j => dbar (A j) z) n := by
  induction n with
  | zero => exact dbar_eq_zero (differentiableAt_const _)
  | succ n ih =>
    have ht (j : ℕ) (hj : j < n) := hd j (Nat.lt_succ_of_lt hj)
    have h₁ : DifferentiableAt ℝ (fun x => sum (fun j => A j x) n) z :=
      DifferentiableAt.fun_sum fun _ hj => ht _ (Finset.mem_range.mp hj)
    simp only [sum_succ]
    rw [dbar_add h₁ (hd _ (Nat.lt_succ_self n)),ih ht]
lemma dbar_formula (hv : ContDiffAt ℝ 1 V z) (hn : V z < n) (ha : ∀ j < n, AnalyticAt ℂ (A j) z) :
    dbar (realize V A) z = sum (fun j => dbar (fun x => gate (V x) j) z * A j z) n := by
  have hd (j) := (gate_smooth hv j).differentiableAt one_ne_zero
  have he (j) (hj : j < n) := (ha j hj).differentiableAt
  have ht := dbar_sum (A := fun j x => gate (V x) j * A j x)
    (fun j hj => (hd j).mul ((he j hj).restrictScalars ℝ))
  rw [dbar_congr (realize_eq hv.continuousAt hn)]
  refine ht.trans (sum_congr fun j hj => ?_)
  rw [dbar_mul (hd j) ((he j hj).restrictScalars ℝ),dbar_eq_zero (he j hj),mul_zero,zero_add,mul_comm]
/-- The constant is independent of the coefficients, the phase,
and the truncation parameter. -/
theorem defect_bound : ∃ K ≥ (0:ℝ), ∀ {V : ℂ → ℝ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C h : ℝ} {m n : ℕ},
    ContDiffAt ℝ 1 V z → (m:ℝ) < V z → V z < n → 0 ≤ C → 0 ≤ h → h*n ≤ 1/2 →
    (∀ j < n, AnalyticAt ℂ (A j) z) → (∀ j, m ≤ j → j < n → ‖A j z‖ ≤ major C h j) →
    ‖dbar (realize V A) z‖ ≤ K*C*‖dbar (fun x => (V x:ℂ)) z‖ * Real.exp (-(m:ℝ)/2) := by
  obtain ⟨K,hK,hder⟩ := derivative_bound
  refine ⟨2*K,by positivity,?_⟩
  intro V A z C h m n hv hm hn hC hh ht ha hb
  let g := fun j => dbar (fun x => gate (V x) j) z * A j z
  let M := K*C*‖dbar (fun x => (V x:ℂ)) z‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hmn : m ≤ n := Nat.cast_le.mp (hm.trans hn).le
  have h₀ : sum g m = 0 := by
    unfold sum
    refine Finset.sum_eq_zero fun j hj => ?_
    have hu : (j:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    rw [show g j = _ * A j z from rfl,dbar_gate_inactive hv.continuousAt (hu.trans_lt hm),zero_mul]
  have h₁ (j : ℕ) (hj : m ≤ j) (hj' : j < n) : ‖g j‖ ≤ major M h j := by
    unfold g
    rw [dbar_gate (hv.differentiableAt one_ne_zero),norm_mul,norm_mul,norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hder _) (norm_nonneg _))
      (hb _ hj hj') (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold major M
    ring
  have h₂ := tail hM hh hmn ht h₁
  rw [h₀,sub_zero] at h₂
  rw [dbar_formula hv hn ha]
  refine h₂.trans ((mul_le_mul_of_nonneg_left (geometric hM hh ht hmn) two_pos.le).trans_eq ?_)
  unfold M
  ring
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.Defect
section -- module Hilbert16.Transfer.Gevrey.Order
noncomputable section
namespace Hilbert16.Transfer.Gevrey
open Set Filter Topology
open Real (smoothTransition)
open Complex CauchyGreen
variable {K C δ X : ℝ} {n m j : ℕ} {a : ℕ → ℂ}
public def lower (δ X : ℝ) := ⌊δ*X/2⌋₊
public def upper (δ X : ℝ) := ⌊δ*X⌋₊+1
public structure Order (K δ X : ℝ) : Prop where
  pos : 0 < δ
  constant : 0 ≤ K
  small : K*δ ≤ 1/4
  large : 8 ≤ δ*X
namespace Order
variable (D : Order K δ X)
include D
lemma size : 0 < X := pos_of_mul_pos_right (by linarith [D.large]) D.pos.le
lemma nonneg : 0 ≤ K/X := div_nonneg D.constant D.size.le
lemma cutoff : 0 ≤ δ*X := by linarith [D.large]
lemma left : (lower δ X:ℝ) < δ*X := by
  have hh := Nat.floor_le (show 0 ≤ δ*X/2 by linarith [D.large])
  unfold lower
  linarith [D.large]
omit D in
lemma right (_D : Order K δ X) : δ*X < (upper δ X:ℝ) := by
  simpa [upper] using Nat.lt_floor_add_one (δ*X)
lemma ratio : K/X*(upper δ X:ℝ) ≤ 1/2 := by
  have h : (upper δ X:ℝ) ≤ 2*(δ*X) := by
    unfold upper
    push_cast
    linarith [Nat.floor_le D.cutoff,D.large]
  rw [div_mul_eq_mul_div,div_le_iff₀ D.size]
  linarith only [mul_le_mul_of_nonneg_left h D.constant,mul_le_mul_of_nonneg_right D.small D.size.le]
lemma exp : Real.exp (-(lower δ X:ℝ)/2) ≤ Real.exp (-(δ/8)*X) := by
  rw [Real.exp_le_exp]
  unfold lower
  linarith [Nat.lt_floor_add_one (δ*X/2),D.large]
lemma bounded (hC : 0 ≤ C) (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a‖ ≤ 2*C :=
  norm_le hC D.nonneg D.cutoff D.right.le D.ratio ha
lemma fixed (hC : 0 ≤ C) (hm : (m:ℝ) ≤ δ*X) (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a - sum a m‖ ≤ 2*major C K m / X^m := by
  refine (fixed_order hC D.nonneg hm D.right.le D.ratio (fun j _ h => ha j h)).trans_eq ?_
  unfold major
  rw [div_pow]
  ring
lemma optimal (hC : 0 ≤ C) (hj : lower δ X ≤ j) (hj' : j ≤ upper δ X)
    (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a - sum a j‖ ≤ 4*C*Real.exp (-(δ/8)*X) :=
  (frozen hC D.nonneg D.left.le D.right.le D.ratio hj hj' (fun k _ h => ha k h)).trans
    (mul_le_mul_of_nonneg_left D.exp (by positivity))
end Order
variable {H : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {z : ℂ}
public def radius (δ : ℝ) (H : ℂ → ℂ) (z : ℂ) := δ*Real.exp (H z).re
lemma radius_smooth (hH : AnalyticAt ℂ H z) (δ : ℝ) {N : ℕ∞} : ContDiffAt ℝ N (radius δ H) z :=
  contDiffAt_const.mul ((reCLM.contDiff.contDiffAt.comp z (hH.restrictScalars (𝕜 := ℝ)).contDiffAt).exp)
lemma radius_deriv (hH : AnalyticAt ℂ H z) (δ : ℝ) (w : ℂ) :
    fderiv ℝ (fun z => (radius δ H z:ℂ)) z w =
      (radius δ H z * (deriv H z * w).re : ℝ) := by
  have h := reCLM.hasFDerivAt.comp z (hH.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd := (ofRealCLM.hasFDerivAt.comp z (h.exp.const_mul δ)).fderiv
  change fderiv ℝ (fun z => (radius δ H z:ℂ)) z = _ at hd
  rw [hd]
  change ↑(δ*(Real.exp (H z).re * (fderiv ℂ H z w).re)) = (↑(radius δ H z * (deriv H z * w).re):ℂ)
  rw [fderiv_eq_deriv_mul,radius,mul_assoc]
lemma radius_bound (hd : 0 ≤ δ) (hH : AnalyticAt ℂ H z) :
    ‖dbar (fun z => (radius δ H z:ℂ)) z‖ ≤ radius δ H z * ‖deriv H z‖ := by
  have hv : 0 ≤ radius δ H z := mul_nonneg hd (Real.exp_pos _).le
  let V := fun z => (radius δ H z:ℂ)
  have hh (w : ℂ) (hw : ‖w‖ = 1) : ‖fderiv ℝ V z w‖ ≤ radius δ H z * ‖deriv H z‖ := by
    unfold V
    rw [radius_deriv hH,norm_real,norm_mul,Real.norm_of_nonneg hv,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hv
    simpa [hw] using abs_re_le_norm (deriv H z * w)
  have ht := norm_add_le (fderiv ℝ V z 1) (I * fderiv ℝ V z I)
  rw [norm_mul,norm_I,one_mul] at ht
  change ‖dbar V z‖ ≤ _
  unfold dbar
  rw [norm_div,norm_ofNat]
  linarith [hh _ norm_one,hh _ norm_I]
theorem optimal_defect : ∃ B ≥ (0:ℝ), ∀ {H : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C K δ : ℝ},
    AnalyticAt ℂ H z → Order K δ (Real.exp (H z).re) → 0 ≤ C →
    (∀ j < upper δ (Real.exp (H z).re), AnalyticAt ℂ (A j) z ∧ ‖A j z‖ ≤ major C (K/Real.exp (H z).re) j) →
    ‖dbar (realize (radius δ H) A) z‖ ≤ B*C*radius δ H z*‖deriv H z‖*Real.exp (-(δ/8)*Real.exp (H z).re) := by
  obtain ⟨B,hB,h⟩ := defect_bound
  refine ⟨B,hB,?_⟩
  intro H A z C K δ hH D hC ha
  refine (h (radius_smooth hH δ) D.left D.right hC D.nonneg D.ratio
    (fun j hj => (ha _ hj).1) (fun j _ hj => (ha _ hj).2)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (radius_bound D.pos.le hH) (mul_nonneg hB hC)
  rw [← mul_assoc] at hh
  exact mul_le_mul hh D.exp (Real.exp_pos _).le (le_trans (by positivity) hh)
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.Order
section -- module Hilbert16.Transfer.Scale
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Complex
variable {r : Fin (n+1)} {Y : ℝ}
lemma sector_window (hz : z ∈ D.sector i) : z ∈ window B := by
  have h := (D.shape i).at_height hz.1
  have ht := (D.strip_mem hz).2
  exact ⟨by linarith [hz.1],ht.trans_lt ((div_lt_one (D.rate_pos _ hz.1)).mpr (by linarith [h.large]))⟩
lemma exp_deriv_le (D : L.TestPath a b A B U p) (hj : j ≤ i) (hz : z ∈ D.sector i) :
    ‖_root_.deriv (D.Z j) z‖ ≤ Real.exp (L.realPath a b i z.re+1) * (2*L.realPath a b i z.re^2) := by
  have hu := D.sector_mono hj hz
  have ha : L.realPath a b j z.re ≤ L.realPath a b i z.re := by
    rcases hj.eq_or_lt with rfl | hj
    · rfl
    exact sub_nonneg.mp ((D.gapRate hj).pos hz.1).le
  have hr := (abs_le.mp (D.strip j z hu).real_error).2
  have he := (D.hol hu).differentiableAt.hasDerivAt.cexp.deriv
  change _root_.deriv (D.Z j) z = _ at he
  rw [he,norm_mul,norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  have hs : L.rate a b j z.re ≤ L.rate a b i z.re := by
    rcases hj.eq_or_lt with rfl | hj
    · rfl
    exact (D.rate_lt hj hz.1).le
  exact (D.deriv j z (D.strip_mem hu)).trans
    (mul_le_mul_of_nonneg_left (hs.trans ((D.logRate _).upper_sq hz.1)) two_pos.le)
lemma dependent (hr : L.dep r) :
    L.path a b r = fun z => (∑ j, (L.coeff r j:ℂ) * D.Z j z) + b r z := by
  ext z
  rw [path_rule,rule,if_pos hr]
  rfl
lemma dependent_hol (D : L.TestPath a b A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hz : z ∈ D.sector i)
    (hh : AnalyticAt ℂ (b r) z) : AnalyticAt ℂ (L.path a b r) z := by
  rw [D.dependent hr]
  refine (Finset.analyticAt_fun_sum _ fun j _ => ?_).add hh
  by_cases h : L.coeff r j = 0
  · simp only [h,ofReal_zero,zero_mul]; exact analyticAt_const
  exact analyticAt_const.mul (D.hol (D.sector_mono ((L.coeff_le_child h).trans hj) hz)).cexp
lemma dependent_rate (D : L.TestPath a b A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hz : z ∈ D.sector i)
    (hh : AnalyticAt ℂ (b r) z) (hY : ‖_root_.deriv (b r) z‖ ≤ Y) :
    ‖_root_.deriv (L.path a b r) z‖ ≤ ((∑ j, |L.coeff r j|) + |Y|) *
      (Real.exp (L.realPath a b i z.re+1) * (2*L.realPath a b i z.re^2)) := by
  let X := Real.exp (L.realPath a b i z.re+1) * (2*L.realPath a b i z.re^2)
  have hx : 1 ≤ X := by
    have hu := (D.rates i _ hz.1).large
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) (by nlinarith)
  let g := fun j => (L.coeff r j:ℂ) * _root_.deriv (D.Z j) z
  have hd (j : Fin (n+1)) :
      HasDerivAt (fun z => (L.coeff r j:ℂ)*D.Z j z) (g j) z ∧ ‖g j‖ ≤ |L.coeff r j| * X := by
    by_cases h : L.coeff r j = 0
    · simp only [g,h,ofReal_zero,zero_mul,norm_zero,abs_zero,le_refl,and_true]
      exact hasDerivAt_const _ _
    have ht := (L.coeff_le_child h).trans hj
    have he : AnalyticAt ℂ (D.Z j) z := (D.hol (D.sector_mono ht hz)).cexp
    refine ⟨he.differentiableAt.hasDerivAt.const_mul _,?_⟩
    unfold g
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (D.exp_deriv_le ht hz) (abs_nonneg _)
  have he := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hd j).1).add hh.differentiableAt.hasDerivAt).deriv
  rw [D.dependent hr]
  change _root_.deriv (fun z => (∑ j, (L.coeff r j:ℂ)*D.Z j z) + b r z) z = _ at he
  rw [he,add_mul,Finset.sum_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hd j).2))
    ((hY.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg Y) hx)))
lemma cutoff_allowed (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r) (hz : z ∈ D.zone i) :
    D.Allowed i 1 z ‖D.Z r z‖ := by
  have hh : ‖D.Z r z‖ = L.cutoffWeight a b r none z := by simp [Z,cutoffWeight,Defects.Site.secondary,norm_exp]
  rw [hh]
  exact .cutoff i r none le_rfl (D.zone_sector _ hz) hr hi hj (by simp) ((D.motion i).buffer _ hz)
    (fun h => h.false.elim)
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Transfer.Scale
section -- module Hilbert16.Transfer.Summation
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer Gevrey
variable {r : Fin (n+1)} {Y C K : ℝ} {g : ℕ → β × ℂ → ℂ}
public def logScale (i : Fin (n+1)) (x : β × ℂ) := L.path (T.a x.1) (T.b x.1) i x.2
public def modulus (i : Fin (n+1)) (x : β × ℂ) := Real.exp (T.logScale i x).re
lemma modulus_eq (i x) : T.modulus i x = ‖T.Z i x‖ := (Complex.norm_exp _).symm
public def realize (r : Fin (n+1)) (δ : ℝ) (g : ℕ → β × ℂ → ℂ) (x : β × ℂ) :=
  truncate (δ*T.modulus r x) (fun j => g j x)
lemma dependent_log (T : L.Moving m A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hb : ∀ᶠ x in m, L.Holo B Y (T.b x)) :
    ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 (T.logScale r)) x.2 ∧
      ‖deriv (sectionAt x.1 (T.logScale r)) x.2‖ ≤ Real.exp (2*T.val i x) := by
  let c := ((∑ j, |L.coeff r j|)+|Y|) * Real.exp 1 * 2
  have h := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp c 2 one_pos)
  filter_upwards [T.here _ _,(T.anchor _ _).eventually hb,h] with x hx hb h
  let D := T.D x.1
  have hs := D.zone_sector i hx.1
  have hw := D.sector_window hs
  have ht := hb.analytic _ hw r hr
  refine ⟨D.dependent_hol hr hj hs ht,(D.dependent_rate hr hj hs ht (hb.rate _ hw r hr)).trans ?_⟩
  rw [one_mul] at h
  change _ * (Real.exp (T.val i x+1) * (2*T.val i x^2)) ≤ _
  rw [Real.exp_add,two_mul (T.val i x),Real.exp_add]
  unfold c at h
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (T.val i x)).le]
public def Coefficients (r : Fin (n+1)) (C K δ : ℝ) (k : ℕ) (O : β → Set ℂ) (g : ℕ → β × ℂ → ℂ) :=
  ∀ᶠ x in T.points k O, ∀ j < upper δ (T.modulus r x),
    AnalyticAt ℂ (sectionAt x.1 (g j)) x.2 ∧ ‖g j x‖ ≤ major C (K/T.modulus r x) j
variable [m.NeBot]
omit [m.NeBot] in
lemma modulus_cost (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r) (k : ℕ) :
    ∀ᶠ x in T.points k (T.zone i), (T.D x.1).Allowed i 1 x.2 (T.modulus r x) := by
  filter_upwards [T.here _ _] with x hx
  rw [T.modulus_eq]
  exact (T.D x.1).cutoff_allowed hr hj hi hx.1
lemma modulus_large (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r) (k : ℕ) :
    Tendsto (T.modulus r) (T.points k (T.zone i)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (T.val_large i k _)
  filter_upwards [T.modulus_cost hr hj hi k,T.cost i k _ ⟨one_pos,le_rfl⟩ one_pos zero_le_one]
    with x he h
  obtain ⟨_,hh,_,h⟩ := h _ he
  linarith
theorem gevrey_regular_on (T : L.Moving m A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r)
    (hb : ∀ᶠ x in m, L.Holo B Y (T.b x)) (hd : 0 < δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : K*δ ≤ 1/4)
    (ho : T.points k O ≤ T.points k (T.zone i)) (h : T.Coefficients r C K δ k O g) :
    T.Regular i k O (T.realize r δ g) := by
  let W := T.modulus r
  have hw := (T.modulus_large hr hj hi k).mono_left ho
  have ht : ∀ᶠ x in T.points k O, Order K δ (W x) :=
    ((hw.const_mul_atTop hd).eventually_ge_atTop 8).mono fun _ hx => ⟨hd,hK,hs,hx⟩
  have hl := (T.dependent_log (k := k) hr hj hb).filter_mono ho
  refine ⟨?_,⟨0,le_rfl,2*C,by positivity,?_⟩,?_⟩
  · filter_upwards [hl,h,ht] with x hh h ht
    exact Gevrey.smooth (radius_smooth hh.1 δ) ht.right
      (fun j hj => ((h j hj).1.restrictScalars (𝕜 := ℝ)).contDiffAt)
  · filter_upwards [h,ht] with x h ht
    have hh := ht.bounded hC (a := fun j => g j x) (fun j hj => (h j hj).2)
    rw [zero_mul,zero_add]
    exact hh.trans (by linarith [Real.add_one_le_exp (2*C)])
  obtain ⟨H,hH,h'⟩ := optimal_defect
  have hx : 0 < δ/32 := by positivity
  have hp := hw.eventually (Defects.poly_exp (H*C*δ) 1 hx)
  have hm := T.cost i k O ⟨one_pos,le_rfl⟩ hx (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨1,⟨one_pos,le_rfl⟩,δ/16,by positivity,?_⟩
  filter_upwards [hl,h,ht,hp,hm,(T.modulus_cost hr hj hi k).filter_mono ho] with x hl hg ht hp hm hW
  have ht' := h' (A := fun j => sectionAt x.1 (g j)) hl.1 ht hC hg
  obtain ⟨_,hZ,_,hm⟩ := hm _ hW
  refine .inr ⟨W x,hW,ht'.trans ?_⟩
  have hd' : ‖deriv (sectionAt x.1 (T.logScale r)) x.2‖ ≤ Real.exp (δ/32*W x) :=
    hl.2.trans (Real.exp_le_exp.mpr (by unfold W; linarith))
  rw [pow_one] at hp
  change H*C*(δ*W x)*_ * Real.exp (-(δ/8)*W x) ≤ _
  rw [← mul_assoc (H*C)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hp hd' (norm_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  unfold W
  ring
theorem gevrey_regular (T : L.Moving m A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r)
    (hb : ∀ᶠ x in m, L.Holo B Y (T.b x)) (hd : 0 < δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : K*δ ≤ 1/4)
    (h : T.Coefficients r C K δ k (T.zone i) g) :
    T.Regular i k (T.zone i) (T.realize r δ g) := by
  exact T.gevrey_regular_on hr hj hi hb hd hC hK hs le_rfl h
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Summation
section -- module Hilbert16.Transfer.Buffer
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
public def re (i : Fin (n+1)) (x : β × ℂ) : ℝ := (T.Z i x).re
lemma log_error (i k) :
    ∀ᶠ x in T.points k (T.sector i), |(T.logScale i x).re - T.val i x| ≤ 1 :=
  (T.here _ _).mono fun x hx => ((T.D x.1).strip _ _ hx.1).real_error
lemma buffer (i k) : ∀ᶠ x in T.points k (T.zone i),
    A * ∑ j ∈ Finset.Iio i, T.re j x ≤ T.re i x := by
  filter_upwards [T.here _ _,(T.val_large i k _).eventually_ge_atTop (2*U+1),
    (T.log_error i k).filter_mono (T.sectors k i)] with x hx hv he
  let D := T.D x.1
  obtain ⟨q,hq,hs⟩ := (D.motion i).buffer _ hx.1
  let z := T.logScale i x
  have hz : 2*q ≤ z.re := by unfold z; linarith [(abs_le.mp he).1,hq.2]
  have hn : 2*q ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hc : 0 ≤ (correction q z).re := (by positivity : 0 ≤ ‖Complex.exp z‖ / (2*‖z‖^(q+1))).trans
    (correction_lower (z := z) (by linarith [hq.1]) (D.zone_sector i hx.1).2.2 hq.1 hn)
  simp only [sideFn,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.re_sum] at hs
  change 0 ≤ T.re i x - A * (∑ j ∈ Finset.Iio i,T.re j x) - (correction q z).re at hs
  linarith
lemma re_exp (i k) : ∀ᶠ x in T.points k (T.zone i), Real.exp (T.val i x / 2) ≤ T.re i x := by
  have h := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp 4 T.N (by norm_num : 0 < (1/2:ℝ)))
  filter_upwards [T.here _ _,h,(T.val_large i k _).eventually_ge_atTop 1] with x hx h hv
  let D := T.D x.1
  let v := T.val i x
  let c := Real.cos (T.logScale i x).im
  have t := D.strip i _ (D.zone_sector i hx.1)
  obtain ⟨q,hq,hb⟩ := (D.motion i).buffer _ hx.1
  have hpoly := t.poly q hq hb
  change 1 ≤ 2*c*v^D.N at hpoly
  rw [(T.common x.1).2] at hpoly
  have hc : 0 ≤ c := by
    have hv' : 0 ≤ v^T.N := pow_nonneg (zero_le_one.trans hv) _
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn.le hv']
  change 4*v^T.N ≤ Real.exp (1/2*v) at h
  rw [one_div_mul_eq_div] at h
  have ht : 2 ≤ Real.exp (v/2) * c := by linarith only [mul_le_mul_of_nonneg_right h hc,hpoly]
  have hh : Real.exp v / 2 * c ≤ T.re i x := t.amplitude.1
  rw [show Real.exp v = Real.exp (v/2)*Real.exp (v/2) by rw [← Real.exp_add,add_halves]] at hh
  change Real.exp (v/2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (v/2)).le,hh]
lemma re_large (i k) : Tendsto (T.re i) (T.points k (T.zone i)) atTop :=
  tendsto_atTop_mono' _ (T.re_exp i k)
    (Real.tendsto_exp_atTop.comp ((T.val_large i k _).atTop_div_const two_pos))
lemma log_small (i k) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.zone i), (T.logScale i x).re ≤ δ * T.re i x := by
  have h := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp (2/δ) 1 (by norm_num : 0 < (1/2:ℝ)))
  filter_upwards [h,T.re_exp i k,(T.val_large i k _).eventually_ge_atTop 1,
    (T.log_error i k).filter_mono (T.sectors k i)] with x h he hv hw
  rw [pow_one,one_div_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ hd] at h
  linarith only [(abs_le.mp hw).2,h,mul_le_mul_of_nonneg_right he hd.le,hv]
lemma collar_narrow (i k) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.collar i ε), T.re i x ≤ δ * T.modulus i x := by
  have hr := (T.collar_core i k he).trans (T.core_sector _ _ ⟨half_pos he.1,by linarith [he.2]⟩)
  filter_upwards [T.here _ _,T.collar_size i k ε,(T.log_error i k).filter_mono hr,
    (T.val_large i k _).eventually_ge_atTop (6*Real.exp 1/δ)] with x hx hs hw hv
  let D := T.D x.1
  have hu := (T.back _ _).le.trans hx.2
  let d := L.rate (T.a x.1) (T.b x.1) i x.2.re
  have hp : 0 < d := D.rate_pos i hu
  have hv' : T.val i x / 2 ≤ d := (D.logRate i).lower _ hu
  rw [div_le_iff₀ hd] at hv
  have ht : 3 * Real.exp 1 ≤ δ * d := by linarith only [hv,mul_le_mul_of_nonneg_right hv' hd.le]
  have hm : Real.exp (T.val i x) ≤ Real.exp 1 * T.modulus i x := by
    rw [modulus,← Real.exp_add,Real.exp_le_exp]
    linarith [(abs_le.mp hw).1]
  refine hs.2.2.trans ?_
  have hh : 3*ε*T.V i x ≤ 3*T.V i x := mul_le_mul_of_nonneg_right (by linarith [he.2]) hs.1
  refine hh.trans ?_
  change 3*(Real.exp (T.val i x)/d) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ T.modulus i x from (Real.exp_pos _).le),hm]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Buffer
section -- module Hilbert16.Transfer.Affine
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable (c : Fin (n+1) → ℝ) (S : Finset (Fin (n+1))) {R ρ : ℝ}
public def layer (x : β × ℂ) := ∑ j ∈ S, (c j:ℂ) * T.Z j x
public def action (i : Fin (n+1)) (ρ : ℝ) (G : β × ℂ → ℂ) (x : β × ℂ) :=
  ρ * T.Z i x + (T.layer c (Finset.Iio i) x + G x)
lemma layer_re (x) : (T.layer c S x).re = ∑ j ∈ S, c j * T.re j x := by
  simp [layer,Complex.re_sum,Complex.mul_re,re]
lemma action_re (i ρ G x) : (T.action c i ρ G x).re =
    ρ * T.re i x + (T.layer c (Finset.Iio i) x).re + (G x).re := by
  simp [action,Complex.mul_re,re,add_assoc]
lemma layer_real_le {x} {Y : ℝ} (h : ∀ j ∈ S, |T.re j x| ≤ Y) :
    |(T.layer c S x).re| ≤ (∑ j ∈ S, |c j|) * Y := by
  rw [T.layer_re,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)))
lemma layer_le {x} {Y : ℝ} (h : ∀ j ∈ S, T.modulus j x ≤ Y) :
    ‖T.layer c S x‖ ≤ (∑ j ∈ S, |c j|) * Y := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← T.modulus_eq]
  exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)
lemma nested_log (hj : j ≤ i) (k) : T.points k (T.sector i) ≤ T.points k (T.sector j) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => (T.D x.1).sector_mono hj hx.1)
lemma Z_hol (T : L.Moving m A B U p) (hj : j ≤ i) (k) :
    ∀ᶠ x in T.points k (T.sector i), AnalyticAt ℂ (sectionAt x.1 (T.Z j)) x.2 :=
  (T.here _ _).mono fun x h => ((T.D x.1).hol ((T.D x.1).sector_mono hj h.1)).cexp
lemma layer_hol (T : L.Moving m A B U p) (h : ∀ j ∈ S, c j ≠ 0 → j ≤ i) (k) :
    ∀ᶠ x in T.points k (T.sector i), AnalyticAt ℂ (sectionAt x.1 (T.layer c S)) x.2 := by
  filter_upwards [T.here _ _] with x hx
  refine Finset.analyticAt_fun_sum S fun j hj => ?_
  by_cases ht : c j = 0
  · simp only [ht,Complex.ofReal_zero,zero_mul]; exact analyticAt_const
  exact analyticAt_const.mul ((T.D x.1).hol ((T.D x.1).sector_mono (h j hj ht) hx.1)).cexp
lemma modulus_order (hj : j < i) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.sector i), T.modulus j x ≤ δ*T.modulus i x := by
  filter_upwards [T.log_error i k,(T.log_error j k).filter_mono (T.nested_log hj.le k),
    (T.gap_large hj k _).eventually_ge_atTop (2 - Real.log δ)] with x hi hj hv
  unfold modulus
  rw [← Real.exp_log hd,← Real.exp_add,Real.exp_le_exp]
  change 2 - Real.log δ ≤ T.val i x - T.val j x at hv
  linarith [(abs_le.mp hi).1,(abs_le.mp hj).2]
lemma modulus_sector (i k) : Tendsto (T.modulus i) (T.points k (T.sector i)) atTop := by
  apply Real.tendsto_exp_atTop.comp
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [T.log_error i k,(T.val_large i k _).eventually_ge_atTop (M+1)] with x hw hv
  linarith [(abs_le.mp hw).1]
lemma layer_order (i k) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.sector i), ‖T.layer c (Finset.Iio i) x‖ ≤ δ*T.modulus i x := by
  let S := Finset.Iio i
  let C := ∑ j ∈ S, |c j|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ∀ᶠ x in T.points k (T.sector i), ∀ j ∈ S,
      T.modulus j x ≤ (δ/(C+1))*T.modulus i x :=
    (eventually_all_finset S).mpr fun _ hj => T.modulus_order (Finset.mem_Iio.mp hj) (by positivity) k
  filter_upwards [h] with x h
  refine (T.layer_le c S h).trans ?_
  change C*(δ/(C+1)*_) ≤ _
  rw [← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (Real.exp_pos _).le
  linarith
lemma layer_buffer (hA : 0 < A) (i k) : ∀ᶠ x in T.points k (T.zone i),
    |(T.layer c (Finset.Iio i) x).re| ≤ ((∑ j ∈ Finset.Iio i, |c j|)/A) * T.re i x := by
  let S := Finset.Iio i
  have h : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ S, 0 ≤ T.re j x :=
    (eventually_all_finset S).mpr fun j hj => (T.nonneg k j).filter_mono
      ((T.sectors k i).trans (T.nested_log (Finset.mem_Iio.mp hj).le k))
  filter_upwards [h,T.buffer i k] with x h ht
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply T.layer_real_le
  intro j hj
  rw [abs_of_nonneg (h j hj)]
  exact (Finset.single_le_sum h hj).trans ((le_div_iff₀ hA).mpr (by rw [mul_comm]; exact ht))
lemma layer_core (i k) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.core i ε), |(T.layer c (Finset.Iio i) x).re| ≤ δ*T.re i x := by
  let S := Finset.Iio i
  let C := ∑ j ∈ S, |c j|
  have hs := T.core_sector i k he
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ∀ᶠ x in T.points k (T.core i ε), ∀ j ∈ S,
      |T.re j x| ≤ (δ/(C+1))*T.re i x := by
    refine (eventually_all_finset S).mpr fun j hj => ?_
    have ht := Finset.mem_Iio.mp hj
    filter_upwards [T.core_order ht he (show 0 < δ/(C+1) by positivity) k,
      (T.nonneg k j).filter_mono (hs.trans (T.nested_log ht.le k))] with x h hn
    exact (abs_of_nonneg hn).le.trans h
  filter_upwards [h,(T.nonneg k i).filter_mono hs] with x h hn
  refine (T.layer_real_le c S h).trans ?_
  change C*(δ/(C+1)*_) ≤ _
  rw [← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) hn
  linarith
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Affine
section -- module Hilbert16.Transfer.One.Estimate
noncomputable section
open Filter Function Topology
namespace Hilbert16.Expansion
variable {X : Type} {l : Filter X} {V : X → ℝ} {F G : X → ℂ} {c d : ℝ}
lemma Estimate.sum {ι : Type} {s : Finset ι} {g : ι → X → ℂ}
    (h : ∀ i ∈ s, Estimate l V (g i) c) : Estimate l V (∑ i ∈ s, g i) c := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,Eventually.of_forall fun _ => by simp [Real.exp_nonneg]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))
lemma Estimate.mono (h : Estimate l V G c) (hF : ∀ᶠ x in l, ‖F x‖ ≤ ‖G x‖) : Estimate l V F c :=
  let ⟨B,h⟩ := h
  ⟨B,hF.and h |>.mono fun _ hx => hx.1.trans hx.2⟩
lemma Estimate.of_bound {C : ℝ} (h : ∀ᶠ x in l, ‖F x‖ ≤ C) : Estimate l V F 0 :=
  ⟨C,h.mono fun x hx => hx.trans (by rw [zero_mul,sub_zero]; linarith [Real.add_one_le_exp C])⟩
lemma Estimate.of_subexponential (h : Subexponential l V F) (hc : c < 0) : Estimate l V F c := by
  simpa using h (-c) (neg_pos.mpr hc)
lemma Estimate.add_bound {H : X → ℂ} (h : Estimate l V F c) (k : Estimate l V G c)
    (hs : ∀ᶠ x in l, ‖H x‖ ≤ ‖F x‖ + ‖G x‖) : Estimate l V H c := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨Real.log (Real.exp A + Real.exp B),?_⟩
  filter_upwards [hs,h,k] with x hs hx kx
  refine (hs.trans (add_le_add hx kx)).trans_eq ?_
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log (by positivity),add_div]
lemma Estimate.neg (h : Estimate l V F c) : Estimate l V (-F) c :=
  h.mono (Eventually.of_forall fun _ => by simp)
lemma Estimate.sub (h : Estimate l V F c) (k : Estimate l V G c) : Estimate l V (F-G) c := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
lemma Estimate.mul_bounded {C : ℝ} (h : Estimate l V F c) (k : ∀ᶠ x in l, ‖G x‖ ≤ C) :
    Estimate l V (G*F) c := by
  simpa using (Estimate.of_bound k).mul h
lemma Estimate.mul_subexponential (h : Estimate l V F c) (k : Subexponential l V G) (hcd : d < c) :
    Estimate l V (G*F) d := by
  simpa using (Estimate.of_subexponential k (sub_neg.mpr hcd)).mul h
lemma Subexponential.bounded {C : ℝ} (h : ∀ᶠ x in l, ‖F x‖ ≤ C) (hv : ∀ᶠ x in l, 0 ≤ V x) :
    Subexponential l V F := fun _ hp => (Estimate.of_bound h).weaken hv (neg_nonpos.mpr hp.le)
lemma Subexponential.add (h : Subexponential l V F) (k : Subexponential l V G) : Subexponential l V (F+G) :=
  fun c hc => (h c hc).add (k c hc)
lemma Subexponential.mul (h : Subexponential l V F) (k : Subexponential l V G) : Subexponential l V (F*G) := by
  intro c hc
  rw [show -c = -(c/2) + -(c/2) by ring]
  exact (h (c/2) (half_pos hc)).mul (k (c/2) (half_pos hc))
lemma Subexponential.pow (h : Subexponential l V F) (hv : ∀ᶠ x in l, 0 ≤ V x) (k : ℕ) :
    Subexponential l V (F^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact bounded (C := 1) (Eventually.of_forall fun _ => by simp) hv
  | succ k ih => rw [pow_succ]; exact ih.mul h
lemma Subexponential.of_norm (h : Subexponential l V F) : Subexponential l V (fun x => (‖F x‖:ℂ)) :=
  fun c hc => (h c hc).mono (Eventually.of_forall fun _ => by simp)
lemma Subexponential.log_bound (h : Subexponential l V F) (hv : Tendsto V l atTop) (hc : 0 < c) :
    ∀ᶠ x in l, Real.log (2+‖F x‖) ≤ c*V x := by
  have hu : Subexponential l V (fun _ => (2:ℂ)) :=
    bounded (C := 2) (Eventually.of_forall fun _ => by simp) (hv.eventually_ge_atTop 0)
  filter_upwards [((hu.add h.of_norm) _ (half_pos hc)).absorb hv (show -c < -(c/2) by linarith)]
    with x hx
  rw [Real.log_le_iff_le_exp (by positivity)]
  simpa [← Complex.ofReal_ofNat,← Complex.ofReal_add,abs_of_nonneg (show 0 ≤ 2+‖F x‖ by positivity)] using hx
end Hilbert16.Expansion
end
end -- module Hilbert16.Transfer.One.Estimate
section -- module Hilbert16.Transfer.One.Rates
noncomputable section
open Filter Topology
namespace Hilbert16.Transfer.One
open Expansion
variable {X : Type} {l : Filter X} {V W : X → ℝ} {Q F : X → ℂ} {ρ c d B δ γ : ℝ}
public structure Domain (l : Filter X) (Q : X → ℂ) : Prop where
  large : Tendsto (fun x => ‖Q x‖) l atTop
  cone : Tendsto (fun x => (Q x).re / Real.log (2+‖Q x‖)) l atTop
lemma Domain.build (hv : Tendsto V l atTop) (hs : Subexponential l V Q) (hd : 0 < d)
    (hb : ∀ᶠ x in l, d * V x ≤ (Q x).re) : Domain l Q := by
  refine ⟨tendsto_atTop_mono' l (hb.mono fun _ h =>
    h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (hv.const_mul_atTop hd),?_⟩
  refine tendsto_atTop.mpr fun C => ?_
  have ha : 0 < |C|+1 := by positivity
  filter_upwards [hb,hs.log_bound hv (div_pos hd ha)] with x hb hx
  have hp := Real.log_pos (show 1 < 2+‖Q x‖ by linarith [norm_nonneg (Q x)])
  rw [div_mul_eq_mul_div,le_div_iff₀ ha] at hx
  rw [le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]
/-- V is the real part of the current scale and W its modulus. -/
public structure Rates (l : Filter X) (V W : X → ℝ) (Q : X → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  large : Tendsto V l atTop
  shape : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖ ∧ ‖Q x‖ ≤ 2*ρ*W x
  leading : ∀ c < ρ, ∀ᶠ x in l, c*V x ≤ (Q x).re
  growth : Subexponential l V Q
  narrow : ∀ c > (0:ℝ), ∀ᶠ x in l, V x ≤ c*W x
namespace Rates
variable (R : Rates l V W Q ρ)
include R
lemma domain : Domain l Q := Domain.build R.large R.growth (half_pos R.pos) (R.leading _ (half_lt_self R.pos))
lemma width : Tendsto W l atTop := by
  have h := R.narrow _ one_pos
  simp only [one_mul] at h
  exact tendsto_atTop_mono' _ h R.large
lemma action (hc : 0 < c) (hd : d < c * ρ) : Estimate l V (weight Q (-c)) d := by
  refine weight_bound ?_
  have hp : d/c < ρ := (div_lt_iff₀ hc).mpr (by rwa [mul_comm])
  filter_upwards [R.leading _ hp] with x hx
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hx
  linarith
lemma bounded (hc : 0 ≤ c) : ∀ᶠ x in l, ‖weight Q (-c) x‖ ≤ 1 := by
  filter_upwards [R.leading 0 R.pos] with x h
  rw [zero_mul] at h
  rw [norm_weight,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) h
lemma flat (hF : Decays l W F) (d : ℝ) : Estimate l V F d := by
  obtain ⟨c,hc,B,h⟩ := hF
  have ht : 0 < |d|+1 := by positivity
  refine ⟨B,?_⟩
  filter_upwards [h,R.narrow _ (div_pos hc ht),R.large.eventually_ge_atTop 0] with x h hn hv
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht] at hn
  linarith only [hn,hv,mul_le_mul_of_nonneg_right (le_abs_self d) hv]
lemma modulus_flat (hc : 0 < c) (d : ℝ) :
    Estimate l V (fun x => (Real.exp (-c*‖Q x‖):ℂ)) d := by
  apply R.flat
  refine ⟨c*(ρ/2),mul_pos hc (half_pos R.pos),0,?_⟩
  filter_upwards [R.shape] with x h
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h.1 hc.le]
lemma error (hc : 0 < c) (hγ : 0 < γ) (hd : d < γ*ρ) (N : ℕ)
    (h : ∀ᶠ x in l, ‖F x‖ ≤ B * ((1+‖Q x‖)^N * Real.exp (-γ*(Q x).re) + Real.exp (-c*‖Q x‖))) :
    Estimate l V F d := by
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  have hv := R.large.eventually_ge_atTop 0
  let S := fun x => ((1+‖Q x‖:ℝ):ℂ)
  have hs : Subexponential l V S := by
    have h₁ : Subexponential l V (fun _ => (1:ℂ)) :=
      .bounded (C := 1) (Eventually.of_forall fun _ => by simp) hv
    have he : S = (fun _ => (1:ℂ)) + (fun x => (‖Q x‖:ℂ)) := by ext; simp [S]
    rw [he]
    exact h₁.add R.growth.of_norm
  have hb : ∀ᶠ _ in l, ‖(B:ℂ)‖ ≤ |B| := Eventually.of_forall fun _ => by simp
  have ht := ((R.action hγ ha').mul_subexponential (hs.pow hv N) ha).mul_bounded hb
  refine ht.add_bound ((R.modulus_flat hc d).mul_bounded hb) ?_
  filter_upwards [h] with x hx
  simp only [Pi.mul_apply,Pi.pow_apply,norm_mul,norm_pow,norm_weight,S,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1+‖Q x‖ by positivity),abs_of_pos (Real.exp_pos _)]
  rw [← mul_add]
  exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
end Rates
end Hilbert16.Transfer.One
end
end -- module Hilbert16.Transfer.One.Rates
section -- module Hilbert16.Transfer.One.Action
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer.One
variable (c : Fin (n+1) → ℝ) {ρ C : ℝ}
lemma action_shape (hρ : 0 < ρ) (hs : T.points k O ≤ T.points k (T.sector i))
    (hb : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k O, ρ/2*T.modulus i x ≤ ‖T.action c i ρ G x‖ ∧
      ‖T.action c i ρ G x‖ ≤ 2*ρ*T.modulus i x := by
  have ha : 0 < ρ/4 := by positivity
  filter_upwards [hb,(T.layer_order c i k ha).filter_mono hs,
    (((T.modulus_sector i k).const_mul_atTop ha).eventually_ge_atTop C).filter_mono hs] with x h ht hC
  have he := (norm_add_le (T.layer c (Finset.Iio i) x) (G x)).trans (add_le_add ht (h.trans hC))
  let y := (ρ:ℂ)*T.Z i x
  let z := T.layer c (Finset.Iio i) x + G x
  have hy : ‖y‖ = ρ*T.modulus i x := by simp [y,T.modulus_eq,abs_of_pos hρ]
  have h₁ := norm_add_le y z
  have h₂ := norm_sub_le (y+z) z
  rw [add_sub_cancel_right,hy] at h₂
  rw [hy] at h₁
  change ‖z‖ ≤ _ at he
  change _ ≤ ‖y+z‖ ∧ ‖y+z‖ ≤ _
  constructor <;> linarith [norm_nonneg z]
lemma major_growth (hs : T.points k O ≤ T.points k (T.zone i))
    (hb : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C*T.modulus i x) :
    Expansion.Subexponential (T.points k O) (T.re i) G := by
  intro a ha
  refine ⟨C,?_⟩
  filter_upwards [hb,(T.log_small i k ha).filter_mono hs] with x h ht
  rw [neg_mul,sub_neg_eq_add,Real.exp_add]
  exact h.trans (mul_le_mul (by linarith [Real.add_one_le_exp C]) (Real.exp_le_exp.mpr ht)
    (Real.exp_pos _).le (Real.exp_pos _).le)
lemma action_lower {d : ℝ} (hA : 0 < A) (hd : d + (∑ j ∈ Finset.Iio i, |c j|) / A < ρ)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k (T.zone i), d * T.re i x ≤ (T.action c i ρ G x).re := by
  let a := (∑ j ∈ Finset.Iio i, |c j|)/A
  have ht : 0 < ρ-(d+a) := sub_pos.mpr hd
  filter_upwards [hb,T.layer_buffer c hA i k,((T.re_large i k).const_mul_atTop ht).eventually_ge_atTop C]
    with x h hl hx
  rw [T.action_re]
  change _ ≤ a*T.re i x at hl
  linarith only [(abs_le.mp hl).1,(abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1,hx]
lemma action_domain (hA : 0 < A) (hd : (∑ j ∈ Finset.Iio i, |c j|) / A < ρ)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    Transfer.One.Domain (T.points k (T.zone i)) (T.action c i ρ G) := by
  let a := (∑ j ∈ Finset.Iio i, |c j|)/A
  have ha : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hA.le
  have hp := ha.trans_lt hd
  have hq := T.action_shape c hp (T.sectors k i) hb
  refine Domain.build (T.re_large i k) (T.major_growth le_rfl (hq.mono fun _ h => h.2))
    (half_pos (sub_pos.mpr hd)) (T.action_lower c hA (by linarith) hb)
variable [m.NeBot]
lemma collar_zone (i k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.collar i ε) ≤ T.points k (T.zone i) :=
  (T.collar_core i k he).trans (T.core_zone _ _ ⟨half_pos he.1,by linarith [he.2]⟩)
theorem action_collar (hρ : 0 < ρ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hb : ∀ᶠ x in T.points k (T.collar i ε), ‖G x‖ ≤ C) :
    Transfer.One.Rates (T.points k (T.collar i ε)) (T.re i) (T.modulus i) (T.action c i ρ G) ρ := by
  have hh : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  have ht := T.collar_zone i k he
  have hv := (T.re_large i k).mono_left ht
  have hq := T.action_shape c hρ (ht.trans (T.sectors k i)) hb
  refine ⟨hρ,hv,hq,?_,T.major_growth ht (hq.mono fun _ h => h.2),fun _ hd => T.collar_narrow i k he hd⟩
  intro d hd
  have hp := half_pos (sub_pos.mpr hd)
  filter_upwards [hb,(T.layer_core c i k hh hp).filter_mono (T.collar_core i k he),
    (hv.const_mul_atTop hp).eventually_ge_atTop C] with x h hl hx
  rw [T.action_re]
  linarith only [(abs_le.mp hl).1,(abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1,hx]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.One.Action
section -- module Hilbert16.Transfer.Regular
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open CauchyGreen
variable {T} {C : ℝ}
lemma Growth.bounded (h : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C) : T.Growth i k O G :=
  ⟨0,le_rfl,|C|,abs_nonneg _,h.mono fun _ hx => hx.trans (by
    rw [zero_mul,zero_add]; linarith [Real.add_one_le_exp |C|,le_abs_self C])⟩
lemma Growth.subexponential (h : Expansion.Subexponential (T.points k O) (T.re i) G) : T.Growth i k O G := by
  obtain ⟨C,h⟩ := h _ one_pos
  refine ⟨1,zero_le_one,|C|,abs_nonneg _,?_⟩
  filter_upwards [h] with x h
  exact h.trans (Real.exp_le_exp.mpr (by unfold re; linarith [le_abs_self C]))
lemma Growth.add (hg : T.Growth i k O G) (hf : T.Growth i k O F) (hv : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.Growth i k O (G+F) := by
  obtain ⟨C,hC,K,hK,hg⟩ := hg
  obtain ⟨D,hD,J,hJ,hf⟩ := hf
  refine ⟨C+D,by positivity,K+J+1,by positivity,?_⟩
  filter_upwards [hg,hf,hv] with x hg hf hv
  let X := (C+D)*(T.Z i x).re+(K+J)
  unfold re at hv
  have h₁ : ‖G x‖ ≤ Real.exp X := hg.trans (Real.exp_le_exp.mpr (by unfold X; linarith [mul_nonneg hD hv]))
  have h₂ : ‖F x‖ ≤ Real.exp X := hf.trans (Real.exp_le_exp.mpr (by unfold X; linarith [mul_nonneg hC hv]))
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans
    ((TestPath.two_exp X).trans (Real.exp_le_exp.mpr (by unfold X; linarith)))
lemma Growth.pow (h : T.Growth i k O G) (r : ℕ) : T.Growth i k O (G^r) := by
  induction r with
  | zero => exact Growth.one (Eventually.of_forall fun _ => by simp)
  | succ r ih => rw [pow_succ]; exact h.mul ih
lemma Regular.zero : T.Regular i k O (0 : β × ℂ → ℂ) :=
  .of_hol (Eventually.of_forall fun _ => analyticAt_const) (Growth.one (Eventually.of_forall fun _ => by simp))
variable [m.NeBot]
lemma Regular.add (hg : T.Regular i k O G) (hf : T.Regular i k O F) (hv : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.Regular i k O (G+F) := by
  refine ⟨?_,hg.growth.add hf.growth hv,(hg.costs.add hf.costs).congr ?_⟩
  · filter_upwards [hg.smooth,hf.smooth] with x hg hf using hg.add hf
  filter_upwards [hg.smooth,hf.smooth] with x hg hf
  exact (dbar_add (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
lemma Regular.mul (hg : T.Regular i k O G) (hf : T.Regular i k O F) : T.Regular i k O (G*F) := by
  refine ⟨?_,hf.growth.mul hg.growth,((hf.costs.mul hg.growth).add (hg.costs.mul hf.growth)).congr ?_⟩
  · filter_upwards [hg.smooth,hf.smooth] with x hg hf using hg.mul hf
  filter_upwards [hg.smooth,hf.smooth] with x hg hf
  exact (dbar_mul (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
lemma Regular.sum {ι : Type} {s : Finset ι} {g : ι → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.Regular i k O (g j)) (hv : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.Regular i k O (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact Regular.zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj)) hv
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Regular
section -- module Hilbert16.Transfer.Head
noncomputable section
open Filter Topology
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j r : Fin (n+1)} {c : Fin (n+1) → ℝ}
public def Head (c : Fin (n+1) → ℝ) (i : Fin (n+1)) := 0 < c i ∧ ∀ j > i, c j = 0
lemma head_child (h : L.dep i) : Head (L.coeff i) (L.child i) :=
  ⟨L.coeff_pos h,fun _ hj => by_contra fun h => hj.not_ge (L.coeff_le_child h)⟩
lemma head_difference [l.NeBot] (hi : L.dep i) (hj : L.dep j) (h : j < i) :
    L.child j ≤ L.child i ∧ ∃ r ≤ L.child i, Head (L.coeff i - L.coeff j) r := by
  obtain ⟨r,_,hr,h'⟩ := L.positive_difference hi hj h
  have ha := L.head_child hi
  have hb := L.head_child hj
  have ht : L.child j ≤ L.child i := by
    by_contra! hn
    rcases lt_trichotomy r (L.child j) with he | rfl | he
    · have hp := hb.1
      rw [h' _ he,ha.2 _ hn] at hp
      exact lt_irrefl _ hp
    · rw [ha.2 _ hn] at hr
      exact hb.1.not_ge hr.le
    · rw [ha.2 _ (hn.trans he),hb.2 _ he] at hr
      exact lt_irrefl _ hr
  have hs : r ≤ L.child i := by
    by_contra! hn
    rw [ha.2 _ hn,hb.2 _ (ht.trans_lt hn)] at hr
    exact lt_irrefl _ hr
  exact ⟨ht,r,hs,sub_pos.mpr hr,fun _ he => sub_eq_zero.mpr (h' _ he).symm⟩
public def Buffers (A : ℝ) (c : Fin (n+1) → ℝ) := ∀ i, Head c i → (∑ j ∈ Finset.Iio i, |c j|) / A < c i
lemma eventually_buffers (c : Fin (n+1) → ℝ) : ∀ᶠ A in atTop, Buffers A c := by
  refine eventually_all.mpr fun i => ?_
  by_cases h : Head c i
  · filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop ((∑ j ∈ Finset.Iio i, |c j|)/c i)]
      with A hA ht _
    rw [div_lt_iff₀ h.1] at ht
    rwa [div_lt_iff₀ hA,mul_comm]
  exact Eventually.of_forall fun _ ht => (h ht).elim
public def GapBuffer (A : ℝ) := ∀ i j, Buffers A (L.coeff i - L.coeff j)
lemma gapBuffer : ∀ᶠ A in atTop, L.GapBuffer A :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_buffers _
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable (c : Fin (n+1) → ℝ) {S : Finset (Fin (n+1))}
lemma layer_split (h : ∀ j > i, c j = 0) (x) :
    T.layer c Finset.univ x = (c i:ℂ)*T.Z i x + T.layer c (Finset.Iio i) x := by
  unfold layer
  rw [← Finset.sum_insert (f := fun j => (c j:ℂ)*T.Z j x) (by simp : i ∉ Finset.Iio i)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have he : i < j := by simp only [Finset.mem_insert,Finset.mem_Iio,not_or] at hj; omega
  simp [h j he]
lemma layer_sub (d : Fin (n+1) → ℝ) (x) :
    T.layer (c-d) S x = T.layer c S x - T.layer d S x := by
  simp [layer,sub_mul,Finset.sum_sub_distrib]
lemma layer_large {C : ℝ} (hA : 0 < A) (h : Head c i) (hb : Buffers A c)
    (hG : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    Tendsto (fun x => (T.layer c Finset.univ x + G x).re) (T.points k (T.zone i)) atTop := by
  have hp := half_pos (sub_pos.mpr (hb _ h))
  refine tendsto_atTop_mono' _ ?_ ((T.re_large i k).const_mul_atTop hp)
  filter_upwards [T.action_lower c (ρ := c i) (d := (c i - (∑ j ∈ Finset.Iio i, |c j|)/A)/2) hA
    (by linarith [hb _ h]) hG] with x he
  rw [T.layer_split c h.2,add_assoc]
  exact he
lemma zone_le [m.NeBot] (hj : j ≤ i) (k) : T.points k (T.zone i) ≤ T.points k (T.zone j) := by
  rcases hj.eq_or_lt with rfl | h
  · rfl
  exact (T.sectors k i).trans (T.nested_sector h k)
lemma background_bound {M : ℝ} (hb : ∀ᶠ x in m, L.Holo B M (T.b x)) (hj : L.dep j) (k i) :
    ∀ᶠ x in T.points k (T.zone i), ‖T.b x.1 j x.2‖ ≤ M := by
  filter_upwards [(T.anchor _ _).eventually hb,T.here _ _] with x h hx
  let D := T.D x.1
  exact h.bounded _ (D.sector_window (D.zone_sector _ hx.1)) _ hj
lemma log_rewrite (h : L.dep i) (x) :
    T.logScale i x = T.layer (L.coeff i) Finset.univ x + T.b x.1 i x.2 :=
  congrFun ((T.D x.1).dependent h) _
variable [m.NeBot] [l.NeBot] {r : Fin (n+1)} {M : ℝ}
theorem relative_gap (hA : 0 < A) (hgap : L.GapBuffer A) (hb : ∀ᶠ x in m, L.Holo B M (T.b x))
    (hr : L.dep r) (hj : L.dep j) (h : j < r) (hi : L.child r ≤ i) (k) :
    Tendsto (fun x => (T.logScale r x).re - (T.logScale j x).re) (T.points k (T.zone i)) atTop := by
  obtain ⟨_,u,hu,he⟩ := L.head_difference hr hj h
  let G := fun x : β × ℂ => T.b x.1 r x.2 - T.b x.1 j x.2
  have ht : ∀ᶠ x in T.points k (T.zone u), ‖G x‖ ≤ M+M := by
    filter_upwards [T.background_bound hb hr k u,T.background_bound hb hj k u] with x h h'
    exact (norm_sub_le _ _).trans (add_le_add h h')
  have H := (T.layer_large _ hA he (hgap r j) ht).mono_left (T.zone_le (hu.trans hi) k)
  refine H.congr' (Eventually.of_forall fun x => ?_)
  simp only [T.log_rewrite hr,T.log_rewrite hj,T.layer_sub]
  simp only [G,Complex.sub_re,Complex.add_re]
  ring
lemma relative_modulus (hA : 0 < A) (hgap : L.GapBuffer A) (hb : ∀ᶠ x in m, L.Holo B M (T.b x))
    (hr : L.dep r) (hj : L.dep j) (h : j < r) (hi : L.child r ≤ i) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.zone i), T.modulus j x ≤ δ*T.modulus r x := by
  filter_upwards [(T.relative_gap hA hgap hb hr hj h hi k).eventually_ge_atTop (-Real.log δ)] with x hx
  unfold modulus
  rw [← Real.exp_log hd,← Real.exp_add,Real.exp_le_exp]
  linarith
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Head
section -- module Hilbert16.Transfer.Charges
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable (c : Fin (n+1) → ℝ) {S : Finset (Fin (n+1))} {r : Fin (n+1)} {M : ℝ}
lemma re_buffer (hA : 0 < A) (hj : j ≤ i) (k) :
    ∀ᶠ x in T.points k (T.zone i), |T.re j x| ≤ (1+1/A)*T.re i x := by
  rcases hj.eq_or_lt with rfl | hj
  · filter_upwards [(T.re_large j k).eventually_ge_atTop 0] with x hx
    rw [abs_of_nonneg hx]
    exact le_mul_of_one_le_left hx (by linarith [one_div_pos.mpr hA])
  have hn : ∀ᶠ x in T.points k (T.zone i), ∀ u ∈ Finset.Iio i, 0 ≤ T.re u x :=
    (eventually_all_finset _).mpr fun u hu => (T.nonneg k u).filter_mono
      ((T.sectors k i).trans (T.nested_log (Finset.mem_Iio.mp hu).le k))
  filter_upwards [hn,T.buffer i k,(T.re_large i k).eventually_ge_atTop 0] with x hn ht hv
  have h := Finset.mem_Iio.mpr hj
  rw [abs_of_nonneg (hn _ h)]
  have ha : T.re j x ≤ T.re i x / A := (Finset.single_le_sum hn h).trans ((le_div_iff₀ hA).mpr (by rw [mul_comm]; exact ht))
  rw [add_mul,one_mul,one_div_mul_eq_div]
  linarith
lemma layer_linear (hA : 0 < A) (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i) (k) :
    ∃ D ≥ (0:ℝ), ∀ᶠ x in T.points k (T.zone i), |(T.layer c S x).re| ≤ D*T.re i x := by
  let D := ∑ j ∈ S, |c j|
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ S, c j ≠ 0 → |T.re j x| ≤ (1+1/A)*T.re i x := by
    refine (eventually_all_finset S).mpr fun j hj => ?_
    by_cases ht : c j = 0
    · exact Eventually.of_forall fun _ h => (h ht).elim
    exact (T.re_buffer hA (hc j hj ht) k).mono fun _ h _ => h
  refine ⟨D*(1+1/A),by positivity,?_⟩
  filter_upwards [h] with x hx
  rw [T.layer_re,mul_assoc,show D = ∑ j ∈ S, |c j| from rfl,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  by_cases he : c j = 0
  · simp [he]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j hj he) (abs_nonneg _)
lemma charge_growth (hA : 0 < A) (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ M) (v : ℝ) :
    T.Growth i k (T.zone i) (Expansion.weight (T.layer c S+G) v) := by
  obtain ⟨D,hD,h⟩ := T.layer_linear c hA hc k
  refine ⟨|v| * D,by positivity,|v| * |M|,by positivity,?_⟩
  filter_upwards [hb,h] with x hb h
  have ht := (Complex.abs_re_le_norm _).trans (hb.trans (le_abs_self M))
  rw [Expansion.norm_weight,Real.exp_le_exp,Pi.add_apply,Complex.add_re]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h ht)) (abs_nonneg _)
lemma charge_regular (T : L.Moving m A B U p) (hA : 0 < A) (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i)
    (hh : ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 G) x.2)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ M) (v : ℝ) :
    T.Regular i k (T.zone i) (Expansion.weight (T.layer c S+G) v) := by
  refine Regular.of_hol ?_ (T.charge_growth c hA hc hb v)
  filter_upwards [hh,(T.layer_hol c S hc k).filter_mono (T.sectors k i)] with x hh hf
  exact (analyticAt_const.mul (hf.add hh)).cexp
lemma dependent_growth (hA : 0 < A) (hr : L.dep r) (hi : L.child r ≤ i)
    (hb : ∀ᶠ x in m, L.Holo B M (T.b x)) (k) :
    T.Growth i k (T.zone i) (T.Z r) := by
  let G := fun x : β × ℂ => T.b x.1 r x.2
  have ht : T.Z r = Expansion.weight (T.layer (L.coeff r) Finset.univ+G) 1 := by
    ext x
    simp only [Expansion.weight,Complex.ofReal_one,one_mul,Pi.add_apply]
    exact congrArg Complex.exp (T.log_rewrite hr x)
  rw [ht]
  exact T.charge_growth _ hA (fun _ _ h => (L.coeff_le_child h).trans hi) (T.background_bound hb hr k i) 1
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Charges
section -- module Hilbert16.Transfer.Generated.Stack
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Topology Generated
variable {q n : ℕ} {i j : Fin (n+1)} {c : Fin (n+1) → ℝ}
public def down (h : q ≤ n+1) (u : Fin q) := u.rev.castLE h
public def top (h : q+1 ≤ n+1) : Fin (n+1) := ⟨q,h⟩
lemma down_val (h : q ≤ n+1) (u : Fin q) : (down h u).val = q - (u.val+1) := rfl
lemma down_lt (h : q ≤ n+1) {u v : Fin q} (hu : u < v) : down h v < down h u := by
  simp only [Fin.lt_def,down_val]
  omega
lemma down_le (h : q+1 ≤ n+1) (u : Fin (q+1)) : down h u ≤ top h := by
  simp only [Fin.le_def,down_val,top]
  omega
lemma down_zero (h : q+1 ≤ n+1) : down h 0 = top h := by
  apply Fin.ext
  simp [down_val,top]
lemma down_succ (h : q+1 ≤ n+1) (u : Fin q) :
    down h u.succ = down ((Nat.le_succ _).trans h) u := by
  apply Fin.ext
  simp only [down_val,Fin.val_succ]
  omega
lemma down_exists (h : q+1 ≤ n+1) (hj : j ≤ top h) : ∃ u : Fin (q+1), down h u = j := by
  change j.val ≤ q at hj
  refine ⟨⟨q-j.val,by omega⟩,Fin.ext ?_⟩
  simp only [down_val]
  omega
public def exponent (i : Fin (n+1)) (c : Fin (n+1) → ℝ) : Exponent (i.val+1) :=
  toLex fun j => c (down i.isLt j)
lemma exponent_pos (hj : j ≤ i) (h : Head c j) : 0 < exponent i c := by
  obtain ⟨u,hu⟩ := down_exists i.isLt hj
  refine ⟨u,fun v hv => ?_,?_⟩
  · exact (h.2 _ (hu ▸ down_lt i.isLt hv)).symm
  change 0 < c (down i.isLt u)
  rw [hu]; exact h.1
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Generated
variable {q : ℕ}
public def stack (h : q ≤ n+1) : Fin q → β × ℂ → ℂ := fun u => T.Z (down h u)
lemma stack_head (h : q+1 ≤ n+1) : T.stack h 0 = T.Z (top h) := by rw [stack,down_zero]
lemma stack_tail (h : q+1 ≤ n+1) : Fin.tail (T.stack h) = T.stack ((Nat.le_succ _).trans h) := by
  funext u; exact congrArg T.Z (down_succ h u)
lemma charge_eq (c : Fin (n+1) → ℝ) (i : Fin (n+1)) (x) :
    charge (T.stack i.isLt) (exponent i c) x = T.layer c (Finset.Iic i) x := by
  refine Finset.sum_bij (fun u _ => down i.isLt u) (fun u _ => Finset.mem_Iic.mpr (down_le _ u)) ?_ ?_ ?_
  · intro u _ v _ he
    have ht := congrArg Fin.val he
    simp only [down_val] at ht
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨u,hu⟩ := down_exists i.isLt (Finset.mem_Iic.mp hj)
    exact ⟨u,Finset.mem_univ _,hu⟩
  intro u _
  exact Complex.real_smul
lemma nested_core (hj : j < i) (k) : T.points k (T.sector i) ≤ T.points k (T.core j 1) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => (T.D x.1).core_nested hj hx.1)
lemma re_little (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) (k) :
    Asymptotics.IsLittleO (T.points k (T.core i ε)) (T.re j) (T.re i) := by
  have ht := T.core_sector i k he
  refine Asymptotics.isLittleO_iff.mpr fun d hd => ?_
  filter_upwards [T.core_order hj he hd k,(T.nonneg k i).filter_mono ht,
    (T.nonneg k j).filter_mono (ht.trans (T.nested_log hj.le k))] with x h hp hj
  simpa [re,Real.norm_of_nonneg hp,Real.norm_of_nonneg hj] using h
lemma stack_separated [m.NeBot] (h : q+1 ≤ n+1) (he : ε ∈ Ioc (0:ℝ) 1) (k) :
    Generated.Separated (T.stack h) (T.points k (T.core (top h) ε)) := by
  constructor
  · intro u
    exact (T.re_large _ k).mono_left ((T.core_zone _ _ he).trans (T.zone_le (down_le h u) k))
  intro u v hv
  change Asymptotics.IsLittleO _ (T.re (down h v)) (T.re (down h u))
  rcases (down_le h u).eq_or_lt with hh | hh
  · rw [← hh]; exact T.re_little (down_lt h hv) he k
  exact (T.re_little (down_lt h hv) ⟨one_pos,le_rfl⟩ k).mono
    ((T.core_sector _ _ he).trans (T.nested_core hh k))
lemma first_character (h : q+1 ≤ n+1) (a : ℝ) :
    character (T.stack h) (.ofAdd (Exponent.cons a 0)) = Expansion.weight (T.Z (top h)) (-a) := by
  funext x
  change Complex.exp (-∑ j, ofLex (Exponent.cons a 0) j • T.stack h j x) = _
  rw [Fin.sum_univ_succ]
  simp [Exponent.cons,Expansion.weight,Complex.real_smul,T.stack_head]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Generated.Stack
section -- module Hilbert16.Transfer.Generated.Compact
noncomputable section
namespace Hilbert16.Flags.Generated
open Filter Topology Set
variable {α X Y : Type} [TopologicalSpace X] {l : Filter α} {K : Set X} {ord : α → X}
lemma eventually_compact {p : α → Prop} (hk : IsCompact K) (ho : ∀ᶠ x in l, ord x ∈ K)
    (h : ∀ m ≤ l, ∀ y ∈ K, Tendsto ord m (𝓝 y) → ∀ᶠ x in m, p x) : ∀ᶠ x in l, p x := by
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  obtain ⟨y,hy,ht⟩ := hk.ultrafilter_le_nhds' (u.map ord) (ho.filter_mono hu)
  exact h u hu y hy ht
lemma tendsto_compact {F : α → Y} {g : Filter Y}
    (hk : IsCompact K) (ho : ∀ᶠ x in l, ord x ∈ K)
    (h : ∀ m ≤ l, ∀ y ∈ K, Tendsto ord m (𝓝 y) → Tendsto F m g) : Tendsto F l g :=
  fun s hs => eventually_compact (p := fun x => F x ∈ s) hk ho fun m hm y hy ht => h m hm y hy ht hs
variable {E P I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype P]
  {n : ℕ} {F : P → Space E I ℂ → ℂ} {J : Set E} {t : α → E}
  (A : Generators (n+1) P I) (χ : Character (n+1) α ℂ)
theorem Generators.transition_compact (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (hf : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (F p) (y,0)) (hk : IsCompact J) (ho : ∀ᶠ x in l, t x ∈ J)
    (r : ℝ) (e : Exponent (n+1)) (he : Exponent.head e ≤ r) :
    Tendsto (fun x => χ (.ofAdd (-e)) x * (A.read χ F (t x) x - A.truncate χ F r (t x) x)) l (𝓝 0) :=
  tendsto_compact hk ho fun _ hm _ hy ht => A.transition χ (fun a ha => (hχ a ha).mono_left hm)
    (hf _ hy) ht r e he
lemma bounded_compact {g : Space E I ℂ → ℂ} {u : α → I → ℂ} (hg : ∀ y ∈ J, AnalyticAt ℂ g (y,0))
    (hk : IsCompact J) (ho : ∀ᶠ x in l, t x ∈ J) (hu : Tendsto u l (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ x in l, ‖g (t x,u x)‖ ≤ C ∧ AnalyticAt ℂ g (t x,u x) := by
  have hc : ContinuousOn (fun y => ‖g (y,0)‖) J :=
    fun y hy => (((hg y hy).continuousAt.comp (f := fun y => (y,0)) (continuousAt_id.prodMk continuousAt_const)).norm).continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.image_of_continuousOn hc).bddAbove
  refine ⟨C+1,eventually_compact hk ho fun _ hm y hy ht => ?_⟩
  have hp := ht.prodMk_nhds (hu.mono_left hm)
  have hl := ((hg y hy).continuousAt.tendsto.comp hp).norm
  have h' := hC (mem_image_of_mem _ hy)
  exact (hl.eventually (eventually_le_nhds (h'.trans_lt (lt_add_one _)))).and
    (hp.eventually (hg _ hy).eventually_analyticAt)
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Transfer.Generated.Compact
section -- module Hilbert16.Transfer.Gevrey.Compare
noncomputable section
namespace Hilbert16.Transfer.Gevrey
open Set Filter Topology
open Real (smoothTransition)
variable {K C δ η X Y : ℝ} {a : ℕ → ℂ}
lemma Order.compare (H : Order K δ X) (G : Order K η X) (hC : 0 ≤ C)
    (h₁ : η*X ≤ Y) (h₂ : Y ≤ δ*X) (ha : ∀ j < upper δ X, ‖a j‖ ≤ major C (K/X) j) :
    ‖truncate (δ*X) a - sum a (⌊Y⌋₊+1)‖ ≤ 4*C*Real.exp (-(η/8)*X) := by
  have hl : lower η X ≤ ⌊Y⌋₊+1 :=
    (Nat.floor_mono (show η*X/2 ≤ Y by linarith [G.large])).trans (Nat.le_succ _)
  have hu : ⌊Y⌋₊+1 ≤ upper δ X := Nat.succ_le_succ (Nat.floor_mono h₂)
  exact (frozen hC H.nonneg (G.left.le.trans (h₁.trans h₂)) H.right.le H.ratio hl hu
    (fun j _ hj => ha j hj)).trans (mul_le_mul_of_nonneg_left G.exp (by positivity))
lemma major_div {Q z : ℂ} {j : ℕ} {d : ℝ} (hd : 0 < d) (hX : 0 < X)
    (hz : ‖z‖ ≤ major C K j) (hq : d*X ≤ ‖Q‖) :
    ‖z/Q^j‖ ≤ major C ((K/d)/X) j := by
  rw [norm_div,norm_pow]
  refine (div_le_div₀ ((norm_nonneg z).trans hz) hz (pow_pos (mul_pos hd hX) j)
    (pow_le_pow_left₀ (mul_pos hd hX).le hq _)).trans_eq ?_
  simp only [major,div_pow,mul_pow]
  ring
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.Compare
section -- module Hilbert16.Transfer.One.Column
noncomputable section
open Filter Topology
namespace Hilbert16.Transfer.One
open Expansion
variable {X : Type} {l : Filter X} {V W : X → ℝ} {Q F : X → ℂ} {ρ c d B δ γ : ℝ}
variable {g : ℕ → X → ℂ} {a : ℝ}
public structure Cutoff (ρ : ℝ) where
  C : ℝ
  K : ℝ
  δ : ℝ
  prefactor : 0 ≤ C
  base : 0 ≤ K
  pos : 0 < δ
  small : (K/(ρ/2))*δ ≤ 1/4
namespace Cutoff
public def choose (hρ : 0 < ρ) (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) : Cutoff ρ where
  C := C
  K := K
  δ := (1/4)/(K/(ρ/2)+1)
  prefactor := hC
  base := hK
  pos := by positivity
  small := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
variable (P : Cutoff ρ)
public def Bounds (l : Filter X) (g : ℕ → X → ℂ) :=
  ∀ᶠ x in l, ∀ j, ‖g j x‖ ≤ Gevrey.major P.C P.K j
public def term (Q : X → ℂ) (g : ℕ → X → ℂ) (j : ℕ) (x : X) : ℂ := g j x / Q x ^ j
public def smooth (W : X → ℝ) (Q : X → ℂ) (g : ℕ → X → ℂ) (x : X) : ℂ :=
  Gevrey.truncate (P.δ*W x) (fun j => term Q g j x)
public def frozen (a : ℝ) (Q : X → ℂ) (g : ℕ → X → ℂ) (x : X) : ℂ :=
  Gevrey.sum (fun j => term Q g j x) (⌊a*‖Q x‖⌋₊+1)
lemma order (hρ : 0 < ρ) (hw : Tendsto W l atTop) (ha : 0 < a) (hb : a ≤ P.δ) :
    ∀ᶠ x in l, Gevrey.Order (P.K/(ρ/2)) a (W x) := by
  have hK : 0 ≤ P.K/(ρ/2) := div_nonneg P.base (half_pos hρ).le
  filter_upwards [(hw.const_mul_atTop ha).eventually_ge_atTop 8] with x hx
  exact ⟨ha,hK,(mul_le_mul_of_nonneg_left hb hK).trans P.small,hx⟩
lemma terms (hρ : 0 < ρ) (hw : Tendsto W l atTop) (hq : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖)
    (hg : P.Bounds l g) : ∀ᶠ x in l, ∀ j, ‖term Q g j x‖ ≤ Gevrey.major P.C (P.K/(ρ/2)/W x) j := by
  filter_upwards [hw.eventually_gt_atTop 0,hq,hg] with x hw hq hg j
  exact Gevrey.major_div (half_pos hρ) hw (hg j) hq
lemma bounded (hρ : 0 < ρ) (hw : Tendsto W l atTop) (hq : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖)
    (hg : P.Bounds l g) : ∀ᶠ x in l, ‖P.smooth W Q g x‖ ≤ 2*P.C := by
  filter_upwards [P.terms hρ hw hq hg,P.order hρ hw P.pos le_rfl] with x ht hx
  exact hx.bounded P.prefactor (fun j _ => ht j)
lemma fixed (hρ : 0 < ρ) (hw : Tendsto W l atTop) (hq : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖)
    (hg : P.Bounds l g) (j : ℕ) : ∀ᶠ x in l,
      ‖P.smooth W Q g x - Gevrey.sum (fun i => term Q g i x) j‖ ≤
        2*Gevrey.major P.C (P.K/(ρ/2)) j / W x^j := by
  filter_upwards [P.terms hρ hw hq hg,P.order hρ hw P.pos le_rfl,
    (hw.const_mul_atTop P.pos).eventually_ge_atTop (j:ℝ)] with x ht hx hj
  exact hx.fixed P.prefactor hj (fun i _ => ht i)
lemma compare (R : Rates l V W Q ρ) (hg : P.Bounds l g)
    (ha : 0 < a) (hd : a*(2*ρ) ≤ P.δ) : Decays l W (P.smooth W Q g - frozen a Q g) := by
  let η := a*(ρ/2)
  have hp : 0 < η := mul_pos ha (half_pos R.pos)
  have hη : η ≤ P.δ := (mul_le_mul_of_nonneg_left (show ρ/2 ≤ 2*ρ by linarith [R.pos]) ha.le).trans hd
  refine ⟨η/8,by positivity,4*P.C,?_⟩
  filter_upwards [R.shape,P.terms R.pos R.width (R.shape.mono fun _ h => h.1) hg,
    P.order R.pos R.width P.pos le_rfl,P.order R.pos R.width hp hη] with x h ht hx hy
  have hl : η*W x ≤ a*‖Q x‖ := by unfold η; rw [mul_assoc]; gcongr; exact h.1
  have hu : a*‖Q x‖ ≤ P.δ*W x := by
    linarith only [mul_le_mul_of_nonneg_left h.2 ha.le,mul_le_mul_of_nonneg_right hd hx.size.le]
  refine (hx.compare (a := fun j => term Q g j x) hy P.prefactor hl hu (fun j _ => ht j)).trans ?_
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4*P.C)]) (Real.exp_pos _).le
end Cutoff
end Hilbert16.Transfer.One
end
end -- module Hilbert16.Transfer.One.Column
section -- module Hilbert16.Transfer.One.Extraction
noncomputable section
open Filter Topology
namespace Hilbert16.Transfer.One
open Expansion
variable {X : Type} {l : Filter X} {V W : X → ℝ} {Q F : X → ℂ} {ρ c d B δ γ : ℝ}
public abbrev Columns (X : Type) := ℕ → ℕ → ℕ → X → ℂ
public abbrev Rows (X : Type) := ℕ → ℕ → X → ℂ
public def frozen (a : ℝ) (Q : X → ℂ) (g : Columns X) : Rows X :=
  fun k j => Cutoff.frozen a Q (g k j)
public def smooth (P : ℕ → Cutoff ρ) (W : X → ℝ) (Q : X → ℂ) (g : Columns X) : Rows X :=
  fun k j => (P k).smooth W Q (g k j)
public def row (Q : X → ℂ) (g : Rows X) (k : ℕ) : X → ℂ :=
  ∑ j ∈ Finset.range (k+1), Q^j * g k j
public def rows (γ : ℝ) (Q : X → ℂ) (g : Rows X) (K : ℕ) : X → ℂ :=
  ∑ k ∈ Finset.range (K+1), weight Q (-((k:ℝ)*γ)) * row Q g k
/-- The Gevrey approximation of Lemma 9.29, on a filter.
The constant and decreased exponential rate may depend on a. -/
public def Approximates (l : Filter X) (γ : ℝ) (Q : X → ℂ) (g : Columns X) (F : X → ℂ) : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x in l,
    ‖(F-rows γ Q (frozen a Q g) K) x‖ ≤
      B*((1+‖Q x‖)^N * Real.exp (-(((K:ℝ)+1)*γ)*(Q x).re) + Real.exp (-c*‖Q x‖))
public def Bounded (l : Filter X) (P : ℕ → Cutoff ρ) (g : Columns X) : Prop :=
  ∀ k j, j ≤ k → (P k).Bounds l (g k j)
public def child (γ : ℝ) (H Q : X → ℂ) (g : Rows X) (k : ℕ) :=
  weight H (-((k:ℝ)*γ)) * row Q g k
variable {g : Columns X} {P : ℕ → Cutoff ρ} {H Z : X → ℂ} {K : ℕ}
lemma rows_split (hq : ∀ x, Q x = ρ * Z x + H x) (γ : ℝ) (g : Rows X) (K : ℕ) :
    rows γ Q g K = ∑ k ∈ Finset.range (K+1), weight Z (-((k:ℝ)*γ*ρ)) * child γ H Q g k := by
  unfold rows child
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  congr 1
  ext x
  simp only [weight,hq,Pi.mul_apply,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  ring
lemma Rates.compare_rows (R : Rates l V W Q ρ) (hγ : 0 ≤ γ) (hg : Bounded l P g) (K : ℕ) (d : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Estimate l V
      (rows γ Q (smooth P W Q g) K - rows γ Q (frozen a Q g) K) d := by
  have h : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range (K+1), a*(2*ρ) ≤ (P k).δ := by
    refine (eventually_all_finset _).mpr fun k _ => ?_
    have hp : 0 < 2*ρ := mul_pos two_pos R.pos
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (div_pos (P k).pos hp))] with a ha
    exact (le_div_iff₀ hp).mp ha.le
  filter_upwards [h,self_mem_nhdsWithin] with a ha hp
  unfold rows
  rw [← Finset.sum_sub_distrib]
  refine Estimate.sum fun k hk => ?_
  rw [← mul_sub]
  refine Estimate.mul_bounded ?_ (R.bounded (mul_nonneg (Nat.cast_nonneg _) hγ))
  unfold row
  rw [← Finset.sum_sub_distrib]
  refine Estimate.sum fun j hj => ?_
  rw [← mul_sub]
  have hh := (P k).compare R (hg k j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hp (ha _ hk)
  exact (R.flat hh (d+1)).mul_subexponential (R.growth.pow (R.large.eventually_ge_atTop 0) j) (lt_add_one _)
theorem Rates.extract (R : Rates l V W Q ρ) (hγ : 0 < γ) (hg : Bounded l P g)
    (he : Approximates l γ Q g F) (hd : d < ((K:ℝ)+1)*γ*ρ) :
    Estimate l V (F-rows γ Q (smooth P W Q g) K) d := by
  obtain ⟨N,hN⟩ := he K
  obtain ⟨a,⟨B,c,hc,h⟩,ha⟩ := (hN.and (R.compare_rows hγ.le hg K d)).exists
  have hr := R.error hc (mul_pos (show 0 < (K:ℝ)+1 by positivity) hγ) hd N h
  simpa only [sub_sub_sub_cancel_right] using hr.sub ha
end Hilbert16.Transfer.One
end
end -- module Hilbert16.Transfer.One.Extraction
section -- module Hilbert16.Transfer.One.Intermediate
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {r : Fin (n+1)} {M C ρ : ℝ} {c : Fin (n+1) → ℝ}
public structure Intermediate (c : Fin (n+1) → ℝ) (r i : Fin (n+1)) (M : ℝ) : Prop where
  pos : 0 < A
  gap : L.GapBuffer A
  holo : ∀ᶠ x in m, L.Holo B M (T.b x)
  dep : L.dep r
  support : ∀ j < r, c j ≠ 0 → L.dep j
  lower : L.child r ≤ i
  upper : i < r
variable {T} [l.NeBot] [m.NeBot]
namespace Intermediate
variable (H : T.Intermediate c r i M)
include H
lemma small_layer (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.zone i), ‖T.layer c (Finset.Iio r) x‖ ≤ δ*T.modulus r x := by
  let S := Finset.Iio r
  let D := ∑ j ∈ S, |c j|
  have ht : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hu : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ S,
      ‖(c j:ℂ)*T.Z j x‖ ≤ |c j| * (δ/(D+1)*T.modulus r x) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    by_cases h : c j = 0
    · simp [h]
    have hr := Finset.mem_Iio.mp hj
    filter_upwards [T.relative_modulus H.pos H.gap H.holo H.dep (H.support _ hr h) hr H.lower
      (show 0 < δ/(D+1) by positivity) k] with x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← T.modulus_eq]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  filter_upwards [hu] with x hx
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hx)).trans ?_
  rw [← Finset.sum_mul]
  change D*(δ/(D+1)*_) ≤ _
  rw [← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (Real.exp_pos _).le
  linarith
omit [l.NeBot] in
lemma large (k) : Tendsto (T.modulus r) (T.points k (T.zone i)) atTop :=
  T.modulus_large H.dep H.lower H.upper k
lemma remainder (hd : 0 < δ) (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k (T.zone i), ‖T.layer c (Finset.Iio r) x + G x‖ ≤ δ*T.modulus r x := by
  filter_upwards [hb,H.small_layer (half_pos hd) k,
    ((H.large k).const_mul_atTop (half_pos hd)).eventually_ge_atTop C] with x h ht hC
  exact (norm_add_le _ _).trans (by linarith)
lemma shape (hρ : 0 < ρ) (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k (T.zone i), ρ/2*T.modulus r x ≤ ‖T.action c r ρ G x‖ ∧
      ‖T.action c r ρ G x‖ ≤ 2*ρ*T.modulus r x := by
  filter_upwards [H.remainder (half_pos hρ) hb] with x he
  let y := (ρ:ℂ)*T.Z r x
  let z := T.layer c (Finset.Iio r) x + G x
  have hy : ‖y‖ = ρ*T.modulus r x := by simp [y,T.modulus_eq,abs_of_pos hρ]
  have h₁ := norm_add_le y z
  have h₂ := norm_sub_le (y+z) z
  rw [add_sub_cancel_right,hy] at h₂
  rw [hy] at h₁
  change ‖z‖ ≤ _ at he
  change _ ≤ ‖y+z‖ ∧ ‖y+z‖ ≤ _
  constructor <;> linarith [norm_nonneg z]
omit [m.NeBot] in
lemma analytic (hh : ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 G) x.2) (ρ) :
    ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 (T.action c r ρ G)) x.2 := by
  have h : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ Finset.Iio r,
      AnalyticAt ℂ (fun z => (c j:ℂ)*T.Z j (x.1,z)) x.2 := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    by_cases he : c j = 0
    · simp only [he,Complex.ofReal_zero,zero_mul]; exact Eventually.of_forall fun _ => analyticAt_const
    have hr := Finset.mem_Iio.mp hj
    have hd := H.support j hr he
    have hu := (L.head_difference H.dep hd hr).1.trans H.lower
    filter_upwards [T.dependent_log (k := k) hd hu H.holo] with x hx
    exact analyticAt_const.mul hx.1.cexp
  filter_upwards [hh,h,T.dependent_log (k := k) H.dep H.lower H.holo] with x hg h hr
  exact (analyticAt_const.mul hr.1.cexp).add ((Finset.analyticAt_fun_sum _ h).add hg)
lemma growth (hρ : 0 < ρ) (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    T.Growth i k (T.zone i) (T.action c r ρ G) := by
  obtain ⟨D,hD,J,hJ,h⟩ := T.dependent_growth H.pos H.dep H.lower H.holo k
  refine ⟨D,hD,J+2*ρ,by positivity,?_⟩
  filter_upwards [H.shape hρ hb,h] with x hs h
  rw [← T.modulus_eq] at h
  rw [← add_assoc,Real.exp_add,mul_comm]
  exact hs.2.trans (mul_le_mul (by linarith [Real.add_one_le_exp (2*ρ)]) h
    (Real.exp_pos _).le (Real.exp_pos _).le)
end Intermediate
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.One.Intermediate
section -- module Hilbert16.Transfer.One.Coefficient
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}
public structure Ordinary (G : β × ℂ → ℂ) (g : One.Columns (β × ℂ))
    (E : ℕ → One.Cutoff ρ) (C : ℝ) (O : β → Set ℂ) (k : ℕ) : Prop where
  bound : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C
  hol : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 G) x.2
  coeff : One.Bounded (T.points k O) E g
  analytic : ∀ v u, u ≤ v → ∀ᶠ x in T.points k O, ∀ j, AnalyticAt ℂ (sectionAt x.1 (g v u j)) x.2
lemma Ordinary.restrict {T : L.Moving m A B U p} (hg : T.Ordinary G g E C O k)
    (hh : T.points h P ≤ T.points k O) : T.Ordinary G g E C P h :=
  ⟨hg.bound.filter_mono hh,hg.hol.filter_mono hh,
    fun v u hu => (hg.coeff v u hu).filter_mono hh,fun v u hu => (hg.analytic v u hu).filter_mono hh⟩
public def bandRow (c : Fin (n+1) → ℝ) (r i : Fin (n+1)) (γ : ℝ) (G : β × ℂ → ℂ)
    (E : ℕ → One.Cutoff ρ) (g : One.Columns (β × ℂ)) (v : ℕ) : β × ℂ → ℂ :=
  let Q := T.action c r ρ G
  One.child γ (T.layer c (Finset.Iic i)+G) Q (One.smooth E (T.modulus r) Q g) v
lemma iio_prev (hi : i ≠ 0) : Finset.Iio i = Finset.Iic (prev i) := by
  ext j
  simp only [Finset.mem_Iio,Finset.mem_Iic]
  exact ⟨le_prev,fun h => h.trans_lt (prev_lt hi)⟩
lemma peel (hi : i ≠ 0) :
    T.bandRow c r i γ G E g v =
      Expansion.weight (T.Z i) (-((v:ℝ)*γ*c i)) * T.bandRow c r (prev i) γ G E g v := by
  have ht : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j
    simp only [Finset.mem_Iic,Finset.mem_insert,Finset.mem_Iio]
    exact le_iff_eq_or_lt
  dsimp only [bandRow,One.child]
  rw [← mul_assoc]
  congr 1
  ext x
  simp only [Expansion.weight,Pi.mul_apply,Pi.add_apply,← Complex.exp_add,
    layer,ht,Finset.sum_insert (by simp : i ∉ Finset.Iio i),← iio_prev hi,
    Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  ring
variable {T} [l.NeBot] [m.NeBot]
namespace Intermediate
variable (H : T.Intermediate c r i M)
include H
lemma regular_column (hρ : 0 < ρ) (hg : T.Ordinary G g E C (T.zone i) k) (hu : u ≤ v) :
    T.Regular i k (T.zone i) (One.smooth E (T.modulus r) (T.action c r ρ G) g v u) := by
  let Q := T.action c r ρ G
  let D := E v
  have hs := H.shape hρ hg.bound
  have hb := D.terms hρ (H.large k) (hs.mono fun _ h => h.1) (hg.coeff _ _ hu)
  refine T.gevrey_regular (g := One.Cutoff.term Q (g v u)) H.dep H.lower H.upper H.holo D.pos D.prefactor
    (div_nonneg D.base (half_pos hρ).le) D.small ?_
  filter_upwards [hs,H.analytic hg.hol ρ,hg.analytic _ _ hu,hb] with x hs ha hh hb j _
  have hn : Q x ≠ 0 := norm_pos_iff.mp ((mul_pos (half_pos hρ) (Real.exp_pos _)).trans_le hs.1)
  exact ⟨(hh j).div (ha.pow j) (pow_ne_zero j hn),hb j⟩
theorem regular_row (hρ : 0 < ρ) (hg : T.Ordinary G g E C (T.zone i) k) (v : ℕ) :
    T.Regular i k (T.zone i) (T.bandRow c r i γ G E g v) := by
  have hw := T.charge_regular (S := Finset.Iic i) c H.pos (fun _ hj _ => Finset.mem_Iic.mp hj)
    hg.hol hg.bound (-((v:ℝ)*γ))
  refine hw.mul (Regular.sum ?_ ((T.re_large i k).eventually_ge_atTop 0))
  intro u hu
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  exact (H.regular_column hρ hg hu).multiply ((H.analytic hg.hol ρ).mono fun _ h => h.pow u)
    ((H.growth hρ hg.bound).pow u)
end Intermediate
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.One.Coefficient
section -- module Hilbert16.Transfer.One.Passage
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}
public def frequency (γ ρ : ℝ) (u : ℕ) : ℝ := u*γ*ρ
public def frequencies (γ ρ : ℝ) (v : ℕ) : Finset ℝ :=
  (Finset.range (v+1)).image (frequency γ ρ)
lemma frequency_strict (hγ : 0 < γ) (hρ : 0 < ρ) : StrictMono (frequency γ ρ) :=
  fun _ _ h => mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hγ) hρ
lemma frequency_mem (hu : u ≤ v) : frequency γ ρ u ∈ frequencies γ ρ v :=
  Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩
lemma rim_le (i k) : T.points k (T.rim i) ≤ T.points k (T.zone (prev i)) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)
public structure OnePassage (c : Fin (n+1) → ℝ) (r : Fin (n+1)) (γ : ℝ) (G : β × ℂ → ℂ)
    (E : ℕ → One.Cutoff ρ) (g : One.Columns (β × ℂ)) (F : β × ℂ → ℂ) (M C : ℝ) : Prop where
  exponent : 0 < γ
  rate : 0 < ρ
  path : T.Intermediate c r (L.child r) M
  inputs : T.Ordinary G g E C (T.zone (L.child r)) 0
  approximation : One.Approximates (T.points 0 (T.zone r)) γ (T.action c r ρ G) g F
namespace OnePassage
variable {T} (H : T.OnePassage c r γ G E g F M C)
include H
lemma nonzero : r ≠ 0 := (Fin.zero_le _).trans_lt H.path.upper |>.ne'
lemma intermediate (hi : L.child r ≤ i) (hi' : i < r) : T.Intermediate c r i M :=
  ⟨H.path.pos,H.path.gap,H.path.holo,H.path.dep,H.path.support,hi,hi'⟩
variable [m.NeBot]
lemma ordinary (hi : L.child r ≤ i) : T.Ordinary G g E C (T.zone i) 0 :=
  H.inputs.restrict (T.zone_le hi 0)
lemma row_regular [l.NeBot] (hi : L.child r ≤ i) (hi' : i < r) (v : ℕ) :
    T.Regular i 0 (T.zone i) (T.bandRow c r i γ G E g v) :=
  (H.intermediate hi hi').regular_row H.rate (H.ordinary hi) v
lemma incoming [l.NeBot] (v : ℕ) : T.Regular (prev r) 0 (T.rim r) (T.bandRow c r (prev r) γ G E g v) :=
  (H.row_regular (le_prev H.path.upper) (prev_lt H.nonzero) v).restrict (T.rim_le r 0)
theorem extraction {d : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) (hd : d < frequency γ ρ (v+1)) :
    Expansion.Estimate (T.points 0 (T.collar r ε)) (T.re r)
      (F - ∑ u ∈ Finset.range (v+1), Expansion.weight (T.Z r) (-(frequency γ ρ u)) *
        T.bandRow c r (prev r) γ G E g u) d := by
  let Q := T.action c r ρ G
  have ht := T.collar_zone r 0 he
  have hp := (H.ordinary H.path.upper.le).restrict ht
  have hq := T.action_collar c H.rate he hp.bound
  have ha : One.Approximates (T.points 0 (T.collar r ε)) γ Q g F := by
    intro K
    obtain ⟨N,h⟩ := H.approximation K
    refine ⟨N,?_⟩
    filter_upwards [h] with a h
    obtain ⟨B,b,hb,h⟩ := h
    exact ⟨B,b,hb,h.filter_mono ht⟩
  have hd' : d < ((v:ℝ)+1)*γ*ρ := by simpa [frequency] using hd
  have hs := hq.extract H.exponent hp.coeff ha hd'
  have hu : ∀ x, Q x = (ρ:ℂ) * T.Z r x + (T.layer c (Finset.Iic (prev r)) + G) x := by
    intro x
    unfold Q action
    rw [iio_prev H.nonzero]
    rfl
  rw [One.rows_split hu] at hs
  exact hs
variable {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ}
theorem budget [l.NeBot] (hv : u ≤ v) (hF : raw R w = F)
    (hc : ∀ k ≤ v, child R w (frequency γ ρ k) = T.bandRow c r (prev r) γ G E g k)
    (ha : ∀ k ≤ v, ∀ᶠ x in m, (R x).admissible (w ++ [frequency γ ρ k]))
    (hz : ∀ k < u, ZeroAt (m := m) R (w ++ [frequency γ ρ k])) :
    T.Budget R r w (frequency γ ρ u) (frequencies γ ρ v) := by
  have hs := frequency_strict H.exponent H.rate
  obtain ⟨d,hd,hd'⟩ := exists_between (hs (Nat.lt_succ_of_le hv))
  refine ⟨frequency_mem hv,⟨d,hd,?_⟩,?_,?_,fun h => (H.nonzero h).elim,fun h => (H.nonzero h).elim⟩
  · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 from one_pos)).filter_mono
      nhdsWithin_le_nhds] with ε h₁ h₂
    unfold Expansion.Collars.remainder
    rw [hF,frequencies,Finset.sum_image hs.injective.injOn]
    have h : (∑ k ∈ Finset.range (v+1), Expansion.weight ((T.collars r 0).Z) (-(frequency γ ρ k)) *
        child R w (frequency γ ρ k)) =
        ∑ k ∈ Finset.range (v+1), Expansion.weight (T.Z r) (-(frequency γ ρ k)) *
          T.bandRow c r (prev r) γ G E g k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      rfl
    rw [h]
    exact H.extraction ⟨h₁,h₂.le⟩ hd'
  · intro _ s hs
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
    have hk := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact ⟨ha _ hk,by rw [hc _ hk]; exact T.patchable H.nonzero (H.incoming k)⟩
  intro _ s h h'
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  exact hz k (hs.lt_iff_lt.mp h')
end OnePassage
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.One.Passage
section -- module Hilbert16.Transfer.One.Release
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}
public def finiteRow (c : Fin (n+1) → ℝ) (r : Fin (n+1)) (γ ρ : ℝ) (G : β × ℂ → ℂ)
    (g : One.Columns (β × ℂ)) (v N : ℕ) : β × ℂ → ℂ :=
  let Q := T.action c r ρ G
  One.child γ (T.layer c (Finset.Iic (L.child r))+G) Q
    (fun k j x => Gevrey.sum (fun a => One.Cutoff.term Q (g k j) a x) N) v
lemma child_lower (hr : L.dep r) (k) :
    ∀ᶠ x in T.points k (T.zone (L.child r)), 8/T.M * T.re (L.child r) x ≤ (T.logScale r x).re := by
  filter_upwards [T.here _ _] with x hx
  let D := T.D x.1
  have h := D.strip _ _ (D.zone_sector _ hx.1)
  have hs := h.leading r hr rfl p D.exponent (D.zone_buffer hx.1)
  have ht := h.amplitude.2
  rw [← (T.common _).1,div_mul_eq_mul_div,div_le_iff₀ D.fixed.pos]
  change 8*(Complex.exp (L.path (T.a x.1) (T.b x.1) (L.child r) x.2)).re ≤
    (L.path (T.a x.1) (T.b x.1) r x.2).re * D.M
  linarith only [ht,hs]
lemma Growth.estimate {T : L.Moving m A B U p} (hg : T.Growth i k O G) :
    ∃ s : ℝ, Expansion.Estimate (T.points k O) (T.re i) G s := by
  obtain ⟨H,_,J,_,h⟩ := hg
  refine ⟨-H,J,?_⟩
  simpa only [re,neg_mul,sub_neg_eq_add,add_comm] using h
variable {T} [l.NeBot] [m.NeBot]
namespace OnePassage
variable (H : T.OnePassage c r γ G E g F M C)
include H
lemma release_column (hu : u ≤ v) (N : ℕ) :
    Expansion.Estimate (T.points 0 (T.zone (L.child r))) (T.re (L.child r))
      (One.smooth E (T.modulus r) (T.action c r ρ G) g v u -
        fun x => Gevrey.sum (fun a => One.Cutoff.term (T.action c r ρ G) (g v u) a x) N)
      ((N:ℝ)*(8/T.M)) := by
  have ht := (E v).fixed H.rate (H.path.large 0)
    ((H.path.shape H.rate H.inputs.bound).mono fun _ h => h.1) (H.inputs.coeff _ _ hu) N
  let P := 2*Gevrey.major (E v).C ((E v).K/(ρ/2)) N
  refine ⟨P,?_⟩
  filter_upwards [ht,T.child_lower H.path.dep 0] with x ht hl
  refine ht.trans ?_
  change P / Real.exp (T.logScale r x).re ^ N ≤ _
  rw [Real.exp_sub,← Real.exp_nat_mul]
  refine div_le_div₀ (Real.exp_pos _).le (by linarith [Real.add_one_le_exp P]) (Real.exp_pos _) ?_
  rw [Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
theorem release (v : ℕ) (d : ℝ) : ∀ᶠ N : ℕ in atTop,
    Expansion.Estimate (T.points 0 (T.zone (L.child r))) (T.re (L.child r))
      (T.bandRow c r (L.child r) γ G E g v - T.finiteRow c r γ ρ G g v N) d := by
  let i := L.child r
  let Q := T.action c r ρ G
  let W := Expansion.weight (T.layer c (Finset.Iic i)+G) (-((v:ℝ)*γ))
  let V := T.re i
  let l' := T.points 0 (T.zone i)
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have hp : 0 < T.M := (T.common x).1 ▸ (T.D x).fixed.pos
  have hs : Tendsto (fun N : ℕ => (N:ℝ)*(8/T.M)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hw : T.Growth i 0 (T.zone i) W := T.charge_growth c H.path.pos
    (fun _ hj _ => Finset.mem_Iic.mp hj) H.inputs.bound _
  let R := fun N u => One.smooth E (T.modulus r) Q g v u -
    fun x => Gevrey.sum (fun a => One.Cutoff.term Q (g v u) a x) N
  have he : ∀ᶠ N : ℕ in atTop, ∀ u ∈ Finset.range (v+1), Expansion.Estimate l' V (W * Q^u * R N u) d := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    obtain ⟨s,hg⟩ := (((H.path.growth H.rate H.inputs.bound).pow u).mul hw).estimate
    filter_upwards [hs.eventually_ge_atTop (d-s)] with N hN
    exact (hg.mul (H.release_column (Nat.le_of_lt_succ (Finset.mem_range.mp hu)) N)).weaken
      ((T.re_large i 0).eventually_ge_atTop 0) (by linarith)
  filter_upwards [he] with N ht
  have h := Expansion.Estimate.sum ht
  dsimp only [bandRow,finiteRow,One.child,One.row]
  rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  simp_rw [← mul_sub,← mul_assoc]
  exact h
end OnePassage
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.One.Release
section -- module Hilbert16.Transfer.One.Factors
noncomputable section
namespace Hilbert16.Flags.Layout
open Generated Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j r : Fin (n+1)} {c : Fin (n+1) → ℝ}
public def relative (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (j : Fin (n+1)) :=
  if j < r ∧ c j ≠ 0 then L.coeff r - L.coeff j else L.coeff r
lemma relative_pos [l.NeBot] (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j) (j) :
    0 < exponent (L.child r) (L.relative r c j) := by
  unfold relative
  split
  next h =>
    obtain ⟨_,u,hu,ht⟩ := L.head_difference hr (hc _ h.1 h.2) h.1
    exact exponent_pos hu ht
  exact exponent_pos le_rfl (L.head_child hr)
public def aux (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (ρ : ℝ) (b : Fin (n+1) → ℂ) (a : ℂ)
    (ξ : Fin (n+1) → ℂ) : ℂ :=
  ρ + ((∑ j ∈ Finset.Iio r, (c j:ℂ)*Complex.exp (b j - b r)*ξ j) + Complex.exp (-b r)*a*ξ r)
@[simp] lemma aux_zero (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (ρ b a) :
    aux r c ρ b a 0 = ρ := by simp [aux]
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Generated
open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}
lemma layer_cut (hc : ∀ j, c j ≠ 0 → j ≤ i) (x) :
    T.layer c (Finset.Iic i) x = T.layer c Finset.univ x := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have hz : c j = 0 := by_contra fun h => hj (Finset.mem_Iic.mpr (hc j h))
  simp [hz]
lemma layer_mul (a : ℝ) (c : Fin (n+1) → ℝ) (S x) :
    T.layer (a • c) S x = (a:ℂ) * T.layer c S x := by
  simp [layer,Finset.mul_sum,mul_assoc]
lemma child_eq (hr : L.dep r) (hi : L.child r ≤ i) (x) :
    T.Z r x = Complex.exp (T.layer (L.coeff r) (Finset.Iic i) x + T.b x.1 r x.2) := by
  rw [T.layer_cut (fun _ h => (L.coeff_le_child h).trans hi)]
  exact congrArg Complex.exp (T.log_rewrite hr x)
public def relativeInput (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (x : β × ℂ) (j : Fin (n+1)) :=
  character (T.stack (L.child r).isLt) (.ofAdd (exponent (L.child r) (L.relative r c j))) x
lemma relativeInput_eq (x : β × ℂ) (j) :
    T.relativeInput r c x j = Complex.exp (-T.layer (L.relative r c j) (Finset.Iic (L.child r)) x) :=
  congrArg (fun a => Complex.exp (-a)) (T.charge_eq (L.relative r c j) (L.child r) x)
lemma relative_inv (hr : L.dep r) (x : β × ℂ) :
    T.Z r x * Complex.exp (-T.b x.1 r x.2) * T.relativeInput r c x r = 1 := by
  rw [T.relativeInput_eq,T.child_eq hr le_rfl,relative,if_neg (by simp),
    ← Complex.exp_add,← Complex.exp_add]
  rw [add_neg_cancel_right,add_neg_cancel,Complex.exp_zero]
lemma relative_value [l.NeBot] (hr : L.dep r) (hj : L.dep j) (h : j < r) (hc : c j ≠ 0) (x : β × ℂ) :
    T.Z r x * Complex.exp (T.b x.1 j x.2 - T.b x.1 r x.2) * T.relativeInput r c x j = T.Z j x := by
  rw [T.relativeInput_eq,T.child_eq hr le_rfl,T.child_eq hj (L.head_difference hr hj h).1,
    relative,if_pos ⟨h,hc⟩,T.layer_sub,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring
theorem action_aux [l.NeBot] (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j)
    (b : Fin (n+1) → ℂ) (x : β × ℂ) (he : ∀ j, L.dep j → b j = T.b x.1 j x.2) :
    T.action c r ρ G x = T.Z r x * aux r c ρ b (G x) (T.relativeInput r c x) := by
  have ht : T.Z r x * (∑ j ∈ Finset.Iio r, (c j:ℂ)*Complex.exp (b j-b r)*T.relativeInput r c x j) =
      T.layer c (Finset.Iio r) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hh : c j = 0
    · simp [hh]
    have hj := Finset.mem_Iio.mp hj
    have hp := hc _ hj hh
    rw [he _ hp,he _ hr,← T.relative_value hr hp hj hh x]
    ring
  have hs := T.relative_inv (c := c) hr x
  unfold action aux
  rw [mul_add,mul_add,ht,he _ hr]
  linear_combination -G x * hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.One.Factors
section -- module Hilbert16.Transfer.Generated.Extend
noncomputable section
namespace Hilbert16.Flags.Layout
open Filter Topology Generated
variable {q n : ℕ} {i j : Fin (n+1)} {c : Fin (n+1) → ℝ}
public def extend (_h : q ≤ n+1) (e : Exponent q) (i : Fin (n+1)) :=
  if hi : i.val < q then ofLex e (Fin.rev ⟨i.val,hi⟩) else 0
lemma extend_down (h : q ≤ n+1) (e : Exponent q) (u : Fin q) :
    extend h e (down h u) = ofLex e u := by
  have hu : (down h u).val < q := u.rev.isLt
  rw [extend,dif_pos hu]
  change ofLex e (u.rev.rev) = _
  rw [Fin.rev_rev]
lemma extend_le (h : q+1 ≤ n+1) (e : Exponent (q+1)) (hj : extend h e j ≠ 0) : j ≤ top h := by
  by_contra! hn
  have ht : ¬ j.val < q+1 := by change q < j.val at hn; omega
  exact hj (dif_neg ht)
lemma extend_head (h : q+1 ≤ n+1) {e : Exponent (q+1)} (he : 0 < e) :
    ∃ j ≤ top h, Head (extend h e) j := by
  obtain ⟨u,hu,hp⟩ := he
  refine ⟨down h u,down_le _ _,by rw [extend_down]; exact hp,fun j hj => ?_⟩
  by_cases hj' : j ≤ top h
  · obtain ⟨v,rfl⟩ := down_exists h hj'
    rw [extend_down]
    have hv : v < u := by simp only [Fin.lt_def,down_val] at hj; omega
    exact (hu _ hv).symm
  exact by_contra fun hn => hj' (extend_le h e hn)
lemma extend_tail (h : q+1 ≤ n+1) {e : Exponent (q+1)} (he : Exponent.head e = 0) :
    extend ((Nat.le_succ _).trans h) (Exponent.tail e) = extend h e := by
  funext j
  by_cases hj : j ≤ top h
  · obtain ⟨u,rfl⟩ := down_exists h hj
    rw [extend_down]
    cases u using Fin.cases with
    | zero =>
      have hn : ¬ (down h 0).val < q := by rw [down_zero]; exact lt_irrefl _
      rw [extend,dif_neg hn]
      exact he.symm
    | succ u => rw [down_succ,extend_down]; rfl
  have ht : ¬ j.val < q+1 := by change ¬ j.val ≤ q at hj; omega
  simp [extend,ht,show ¬ j.val < q by omega]
lemma extend_exponent (hc : ∀ j, c j ≠ 0 → j ≤ i) : extend i.isLt (exponent i c) = c := by
  funext j
  by_cases h : j ≤ i
  · obtain ⟨u,rfl⟩ := down_exists i.isLt h
    rw [extend_down]; rfl
  have ht : c j = 0 := by_contra fun hn => h (hc j hn)
  have hj : ¬ j.val < i.val+1 := by omega
  simp [extend,hj,ht]
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Generated
variable {q : ℕ}
lemma extend_charge (h : q+1 ≤ n+1) (e : Exponent (q+1)) (x) :
    charge (T.stack h) e x = T.layer (extend h e) Finset.univ x := by
  have ht : exponent (top h) (extend h e) = e := funext (extend_down h e)
  have hs := T.charge_eq (extend h e) (top h) x
  rw [ht,T.layer_cut (fun _ hx => extend_le h e hx)] at hs
  exact hs
lemma extend_character (h : q+1 ≤ n+1) (e : Exponent (q+1)) :
    character (T.stack h) (.ofAdd e) = Expansion.weight (T.layer (extend h e) Finset.univ) (-1) := by
  funext x
  change Complex.exp (-charge _ e x) = _
  simp [Expansion.weight,T.extend_charge]
lemma character_regular (T : L.Moving m A B U p) (h : q+1 ≤ n+1) (hA : 0 < A) (e : Exponent (q+1)) (k) :
    T.Regular (top h) k (T.zone (top h)) (character (T.stack h) (.ofAdd e)) := by
  rw [T.extend_character,← add_zero (T.layer _ _)]
  exact T.charge_regular _ hA (fun _ _ hx => extend_le h e hx)
    (Eventually.of_forall fun _ => analyticAt_const) (M := 0) (Eventually.of_forall fun _ => by simp) _
lemma character_hol (T : L.Moving m A B U p) (h : q+1 ≤ n+1) (e : Exponent (q+1)) (k) :
    ∀ᶠ x in T.points k (T.zone (top h)),
      AnalyticAt ℂ (sectionAt x.1 (character (T.stack h) (.ofAdd e))) x.2 := by
  rw [T.extend_character]
  filter_upwards [(T.layer_hol _ Finset.univ (fun _ _ hx => extend_le h e hx) k).filter_mono
    (T.sectors k _)] with x hx
  exact (analyticAt_const.mul hx).cexp
theorem character_small [m.NeBot] (h : q+1 ≤ n+1) (hA : 0 < A) {e : Exponent (q+1)}
    (he : 0 < e) (hb : Buffers A (extend h e)) (k) :
    Tendsto (character (T.stack h) (.ofAdd e)) (T.points k (T.zone (top h))) (𝓝 0) := by
  obtain ⟨j,hj,ht⟩ := extend_head h he
  have hs := (T.layer_large (G := 0) (C := 0) (k := k) _ hA ht hb (Eventually.of_forall fun _ => by simp)).mono_left
    (T.zone_le hj k)
  simp only [Pi.zero_apply,add_zero] at hs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [T.extend_character]
  simp only [Expansion.norm_weight,neg_one_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Generated.Extend
section -- module Hilbert16.Transfer.Generated.Band
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Generated
variable {q : ℕ} {Y I P' : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [Fintype P'] [Fintype I] {J : Set Y} {ord : β × ℂ → Y}
  {H : P' → Space Y I ℂ → ℂ} (a : Generators (q+1) P' I) (z : q+1 ≤ n+1)
public def read {q : ℕ} (h : q ≤ n+1) (a : Generators q P' I)
    (H : P' → Space Y I ℂ → ℂ) (ord : β × ℂ → Y) (x : β × ℂ) :=
  a.read (character (T.stack h)) H (ord x) x
public structure OnBand (ord : β × ℂ → Y) (J : Set Y) (i : Fin (n+1)) : Prop where
  compact : IsCompact J
  mem : ∀ᶠ x in T.points 0 (T.zone i), ord x ∈ J
  hol : ∀ᶠ x in T.points 0 (T.zone i), match drift with
    | none => AnalyticAt ℂ (fun w => ord (x.1,w)) x.2
    | some _ => True
variable [m.NeBot]
lemma OnBand.higher {T : L.Moving m A B U p drift} (ho : T.OnBand ord J i) (hi : i ≤ j) :
    T.OnBand ord J j :=
  ⟨ho.compact,ho.mem.filter_mono (T.zone_le hi 0),ho.hol.filter_mono (T.zone_le hi 0)⟩
lemma regular_read (T : L.Moving m A B U p) (hA : 0 < A) (hb : ∀ j, Buffers A (extend z (a.step j)))
    (ho : T.OnBand ord J (top z)) (h : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.Regular (top z) 0 (T.zone (top z)) (T.read z a H ord) := by
  let χ := character (T.stack z)
  let R := a.inputs χ
  let i := top z
  have hr : Tendsto R (T.points 0 (T.zone i)) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => T.character_small z hA (a.pos j) (hb j) 0
  have hl : ∀ᶠ x in T.points 0 (T.zone i), AnalyticAt ℂ (fun w => R (x.1,w)) x.2 := by
    filter_upwards [eventually_all.mpr (fun j => T.character_hol z (a.step j) 0)] with x hx
    exact AnalyticAt.pi hx
  have ht : T.read z a H ord = ∑ u, χ (.ofAdd (a.shift u)) * (fun x => H u (ord x,R x)) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [ht]
  refine Regular.sum ?_ ((T.re_large i 0).eventually_ge_atTop 0)
  intro u _
  obtain ⟨C,hC⟩ := bounded_compact (fun y hy => h y hy u) ho.compact ho.mem hr
  refine (T.character_regular z hA (a.shift u) 0).mul (.of_hol ?_ (.bounded (hC.mono fun _ h => h.1)))
  filter_upwards [hC,ho.hol,hl] with x hC ho hl
  exact hC.2.comp_of_eq (ho.prod hl) rfl
omit [m.NeBot] in
lemma truncate_read (H : P' → Space Y I ℂ → ℂ) (ord : β × ℂ → Y) (d : ℝ) :
    (fun x => a.truncate (character (T.stack z)) H d (ord x) x) =
      ∑ t ∈ a.cut d, Expansion.weight (T.Z (top z)) (-t) *
        T.read ((Nat.le_succ _).trans z) (a.child t) (a.fn H t) ord := by
  funext x
  simp only [Generators.truncate,Generators.term,Finset.sum_apply,Pi.mul_apply,read,
    remaining_character,T.stack_tail,T.first_character]
theorem extraction_read (ho : T.OnBand ord J (top z)) (h : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0))
    (he : ε ∈ Ioc (0:ℝ) 1) (d : ℝ) :
    Expansion.Estimate (T.points 0 (T.collar (top z) ε)) (T.re (top z))
      (T.read z a H ord - ∑ t ∈ a.cut d, Expansion.weight (T.Z (top z)) (-t) *
        T.read ((Nat.le_succ _).trans z) (a.child t) (a.fn H t) ord) d := by
  let i := top z
  have hc := T.collar_core i 0 he
  have hr := T.stack_separated z (show ε/2 ∈ Ioc (0:ℝ) 1 from ⟨half_pos he.1,by linarith [he.2]⟩) 0
  let e := Exponent.cons d (0 : Exponent q)
  have ht := a.transition_compact (character (T.stack z)) (fun u hu => (hr.small _ hu).mono_left hc)
    h ho.compact (ho.mem.filter_mono (T.collar_zone i 0 he)) d e le_rfl
  have hn : -e = Exponent.cons (-d) 0 := by
    apply neg_eq_of_add_eq_zero_left
    simp [e,← Exponent.cons_add]
  rw [hn,T.first_character,neg_neg] at ht
  rw [← T.truncate_read]
  refine ⟨0,?_⟩
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ one_pos)] with x hx
  rw [dist_zero_right,norm_mul,Expansion.norm_weight] at hx
  rw [Real.exp_sub,Real.exp_zero,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hx.le
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Generated.Band
section -- module Hilbert16.Transfer.Tree.Data
noncomputable section
namespace Hilbert16.Transfer
open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}
public abbrev Point (n : ℕ) (Y : Type) := (Fin (n+1) → ℂ) × Y
public structure Support where
  set : Set ℝ
  finite : LeftFinite set
namespace Support
public def cut (s : Support) (d : ℝ) := (s.finite d).toFinset
@[simp] lemma mem_cut {s : Support} {d t : ℝ} : t ∈ s.cut d ↔ t ∈ s.set ∧ t ≤ d :=
  Set.Finite.mem_toFinset _
public instance : Zero Support := ⟨⟨∅,LeftFinite.of_finite finite_empty⟩⟩
theorem ext {a b : Support} (h : ∀ t, t ∈ a.set ↔ t ∈ b.set) : a = b := by
  cases a; cases b; congr 1; exact Set.ext h
@[simp] lemma zero_set : (0:Support).set = ∅ := rfl
@[simp] lemma zero_cut (d) : (0:Support).cut d = ∅ := by ext; simp
public def union (s t : Support) : Support := ⟨s.set ∪ t.set,s.finite.union t.finite⟩
@[simp] lemma union_zero : union 0 0 = 0 := by
  apply Support.ext; intro t; simp [union]
end Support
public inductive Tree (n : ℕ) (Y : Type) : ℕ → Type
  | pair (F : Bool → Y → ℂ) : Tree n Y 0
  | step {q : ℕ} (F : Point n Y → ℂ) (I : Support) (H : ℝ → Tree n Y q) : Tree n Y (q+1)
namespace Tree
public abbrev tip (F : Y → ℂ) : Tree n Y 0 := .pair fun _ => F
public def sign (x : Point n Y) : Bool := decide (0 ≤ (x.1 0).im)
public def root : Tree n Y q → Point n Y → ℂ
  | .pair F => fun x => F (sign x) x.2
  | .step F _ _ => F
public def rows {q : ℕ} : Tree n Y q → List ℝ → Point n Y → ℂ
  | T, [] => T.root
  | .pair _, _::_ => 0
  | .step _ _ H, s::w => rows (H s) w
public def sideArray (σ : Bool) {q : ℕ} : Tree n Y q → List ℝ → Y → ℂ
  | .pair F, [] => F σ
  | .step _ _ H, s::w => sideArray σ (H s) w
  | _, _ => 0
public abbrev array (T : Tree n Y q) := T.sideArray true
/-- The single zero marker used by test-path budgets. No
analyticity of this marker is needed. -/
public def marked (T : Tree n Y q) (w : List ℝ) (y : Y) :=
  if T.array w y = 0 then T.sideArray false w y else T.array w y
lemma marked_eq_zero {T : Tree n Y q} {w y} :
    T.marked w y = 0 ↔ ∀ σ,T.sideArray σ w y = 0 := by
  unfold marked array
  split <;> simp_all
public def zero : (q : ℕ) → Tree n Y q
  | 0 => .tip 0
  | q+1 => .step 0 0 (fun _ => zero q)
public instance : Zero (Tree n Y q) := ⟨zero q⟩
lemma zero_tip : (0 : Tree n Y 0) = .tip 0 := rfl
lemma zero_step : (0 : Tree n Y (q+1)) = .step 0 0 (fun _ => 0) := rfl
@[simp] lemma zero_root : (0 : Tree n Y q).root = 0 := by cases q <;> rfl
@[simp] lemma zero_sideArray (σ) (w : List ℝ) : (0 : Tree n Y q).sideArray σ w = 0 := by
  induction q generalizing w with
  | zero => cases w <;> rfl
  | succ q ih => cases w with
    | nil => rfl
    | cons t w => exact ih w
@[simp] lemma zero_array (w : List ℝ) : (0 : Tree n Y q).array w = 0 := zero_sideArray true w
public def Null (T : Tree n Y q) (O : Set Y) := ∀ w y, y ∈ O → ∀ σ,T.sideArray σ w y = 0
lemma null_zero (O : Set Y) : (0 : Tree n Y q).Null O := by simp [Null]
public def bands (T : Tree n Y q) (O : Set Y) (v : ℂ → Point n Y) : Layout.TestPath.Bands (O → ℂ) where
  band w z := T.rows w (v z)
  array w y := T.marked w y
lemma null_bands {T : Tree n Y q} {O : Set Y} (h : T.Null O) (v) : ∀ w, (T.bands O v).array w = 0 :=
  fun w => funext fun y => marked_eq_zero.mpr (h w y y.2)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
public def Legal {q : ℕ} (O : Set Y) : Tree n Y q → Prop
  | .pair F => ∀ σ,AnalyticOnNhd ℂ (F σ) O
  | .step _ I H => (∀ s ∉ I.set, H s = 0) ∧ ∀ s, Legal O (H s)
lemma legal_zero (O : Set Y) : Legal O (0 : Tree n Y q) := by
  induction q with
  | zero => exact fun _ _ _ => analyticAt_const
  | succ q ih => exact ⟨fun _ _ => rfl,fun _ => ih⟩
end Tree
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Tree.Data
section -- module Hilbert16.Transfer.Tree.Annulus
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
public def breadth (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (z : ℂ) := |z.im| * L.rate a b i z.re
lemma breadth_mono (hu : -B ≤ z.re) (h : j ≤ i) : D.breadth j z ≤ D.breadth i z := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact mul_le_mul_of_nonneg_left (D.rate_lt h hu).le (abs_nonneg _)
lemma phase_lower (h : z ∈ D.sector i) : D.breadth i z/2 ≤ |(L.path a b i z).im| := by
  have ht := ((D.shape i).at_height h.1).turn
  have hi := (le_div_iff₀ ht.rate).mpr h.2.1
  have hm := (convex_Icc 0 _).mul_sub_le_image_sub_of_le_deriv
    ht.continuous (fun x hx => (ht.diff x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => ht.slope x (interior_subset hx)) 0 ⟨le_rfl,(abs_nonneg _).trans hi⟩
    _ ⟨abs_nonneg _,hi⟩ (abs_nonneg _)
  rw [ht.center,sub_zero,sub_zero,(D.shape i).phase_even h.1 hi,Layout.phase,point_re_im] at hm
  unfold breadth; linarith
lemma collar_breadth (hu : -B ≤ z.re) (he : ε ≤ 1) (hz : z ∈ L.goodCollar a b i ε) :
    1/4 ≤ D.breadth i z := by
  have hs := D.strip i z ⟨hu,hz.1,hz.2.1⟩
  have hd : 8 ≤ L.rate a b i z.re := by
    have ht := D.rates i _ hu
    change 8 ≤ _root_.deriv (L.realPath a b i) z.re
    linarith [ht.large,ht.lower]
  have hm : Real.cos (L.path a b i z).im ≤ 1/4 := by
    have he' := hz.2.2.2
    unfold Layout.cosine at he'
    by_contra! hx
    linarith [mul_lt_mul_of_pos_left hx (D.rate_pos i hu)]
  have hp := (cos_right_angle (abs_nonneg _) hz.2.1).1
  rw [Real.cos_abs] at hp
  unfold breadth
  linarith [hs.phase,Real.pi_gt_three]
lemma rim_breadth (hz : z ∈ D.rim i) : 1/4 ≤ D.breadth i z := by
  have hu := (D.zone_sector (prev i) hz.1).1
  let W := L.innerLevel a b i B 1 z.re
  have hl := D.levels i ⟨one_pos,le_rfl⟩
  have hw : 0 < W := hl.pos _ hu
  have ht : W ≤ |z.im| := le_of_not_ge fun h => hz.2 ⟨hu,h⟩
  let w := point z.re W
  have he : w.re = z.re := by simp [w]
  have hi : |w.im| = W := by simp [w,abs_of_pos hw]
  have hc : |w.im| = L.innerLevel a b i B 1 w.re := by rwa [he]
  have hc' := hl.edge w ⟨he.symm ▸ hu,hc.le⟩ hc
  refine (D.collar_breadth (by rwa [he]) le_rfl hc').trans ?_
  rw [breadth,breadth,he,hi]
  exact mul_le_mul_of_nonneg_right ht (D.rate_pos _ hu).le
public def annulus (i : Fin (n+1)) := {z ∈ D.zone i | ∀ j, i < j → 1/4 ≤ D.breadth j z}
@[simp] lemma annulus_last : D.annulus (Fin.last n) = D.zone (Fin.last n) := by
  ext z
  exact ⟨And.left,fun h => ⟨h,fun j hj => ((Fin.le_last j).not_gt hj).elim⟩⟩
lemma rim_annulus (i) : D.rim i ⊆ D.annulus (prev i) := by
  intro z hz
  refine ⟨hz.1,fun j hj => (D.rim_breadth hz).trans (D.breadth_mono (D.zone_sector _ hz.1).1 ?_)⟩
  change i.val-1 < j.val at hj
  omega
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
public def annulus (i : Fin (n+1)) (x : β) := (T.D x).annulus i
@[simp] lemma annulus_last : T.annulus (Fin.last n) = T.zone (Fin.last n) := funext fun _ => TestPath.annulus_last _
lemma annulus_zone (i k) : T.points k (T.annulus i) ≤ T.points k (T.zone i) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)
lemma rim_annulus (i k) : T.points k (T.rim i) ≤ T.points k (T.annulus (prev i)) :=
  T.points_le le_rfl ((T.here _ _).mono fun x h => (T.D x.1).rim_annulus i h.1)
variable [m.NeBot]
lemma collar_annulus_of (h : j ≤ i) (hs : i.val ≤ j.val+1) (k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.collar i ε) ≤ T.points k (T.annulus j) := by
  have ht := (T.collar_zone i k he).trans (T.zone_le h k)
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono ht] with x hx ht
  have hu := (T.back _ _).le.trans hx.2
  exact ⟨ht.1,fun a ha => ((T.D x.1).collar_breadth hu he.2 hx.1).trans
    ((T.D x.1).breadth_mono hu (by omega))⟩
lemma collar_annulus (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.collar i ε) ≤ T.points k (T.annulus i) :=
  T.collar_annulus_of le_rfl (by omega) k he
lemma child_annulus (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.collar i ε) ≤ T.points k (T.annulus (prev i)) :=
  T.collar_annulus_of (by unfold prev; exact Nat.sub_le _ _) (by change i.val ≤ i.val-1+1; omega) k he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Annulus
section -- module Hilbert16.Transfer.Annular.Growth
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}
public def PoleGrowth (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) :=
  ∃ (N : ℕ) (H : ℝ), 0 ≤ H ∧ ∃ K ≥ 0,
    ∀ᶠ x in T.points k O, |x.2.im|^N * ‖G x‖ ≤ Real.exp (H*T.re i x+K)
public structure PoleRegular (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop where
  smooth : T.Smooth k O G
  growth : T.PoleGrowth i k O G
  costs : T.Costs i k O (delta G)
lemma height_small (i k) : ∀ᶠ x in T.points k (T.zone i), |x.2.im| ≤ 1 :=
  (T.here _ _).mono fun x hx => ((T.D x.1).sector_window ((T.D x.1).zone_sector _ hx.1)).2.le
variable {T}
lemma Growth.pole (h : T.Growth i k O G) : T.PoleGrowth i k O G := by
  obtain ⟨H,hH,K,hK,h⟩ := h
  exact ⟨0,H,hH,K,hK,by simpa only [pow_zero,one_mul,re] using h⟩
lemma Regular.pole (h : T.Regular i k O G) : T.PoleRegular i k O G :=
  ⟨h.smooth,h.growth.pole,h.costs⟩
lemma PoleGrowth.restrict (h : T.PoleGrowth i k O G) (hv : T.points t P ≤ T.points k O) :
    T.PoleGrowth i t P G :=
  let ⟨N,H,hH,K,hK,h⟩ := h
  ⟨N,H,hH,K,hK,h.filter_mono hv⟩
lemma PoleRegular.restrict (h : T.PoleRegular i k O G) (hv : T.points t P ≤ T.points k O) :
    T.PoleRegular i t P G :=
  ⟨h.smooth.filter_mono hv,h.growth.restrict hv,h.costs.restrict hv⟩
lemma PoleGrowth.mul (hg : T.PoleGrowth i k O G) (hf : T.PoleGrowth i k O F) :
    T.PoleGrowth i k O (G*F) := by
  obtain ⟨N,H,hH,K,hK,hg⟩ := hg
  obtain ⟨M,C,hC,D,hD,hf⟩ := hf
  refine ⟨N+M,H+C,by positivity,K+D,by positivity,?_⟩
  filter_upwards [hg,hf] with x hg hf
  rw [Pi.mul_apply,norm_mul,pow_add,mul_mul_mul_comm]
  refine (mul_le_mul hg hf (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring
lemma PoleGrowth.add (hg : T.PoleGrowth i k O G) (hf : T.PoleGrowth i k O F)
    (ho : T.points k O ≤ T.points k (T.zone i)) : T.PoleGrowth i k O (G+F) := by
  obtain ⟨N,H,hH,K,hK,hg⟩ := hg
  obtain ⟨M,C,hC,D,hD,hf⟩ := hf
  refine ⟨max N M,H+C,by positivity,K+D+1,by positivity,?_⟩
  filter_upwards [hg,hf,(T.height_small _ _).filter_mono ho,
    ((T.re_large _ _).eventually_ge_atTop 0).filter_mono ho] with x hg hf ht hx
  let Y := (H+C)*T.re i x+(K+D)
  have hh (n) (hn : n ≤ max N M) (z : ℂ) (J : ℝ) (hj : J ≤ Y)
      (hz : |x.2.im|^n * ‖z‖ ≤ Real.exp J) : |x.2.im|^(max N M) * ‖z‖ ≤ Real.exp Y :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) ht hn) (norm_nonneg _)).trans hz).trans
      (Real.exp_le_exp.mpr hj)
  have he := hh _ (le_max_left _ _) _ _ (by unfold Y; linarith [mul_nonneg hC hx]) hg
  have hv := hh _ (le_max_right _ _) _ _ (by unfold Y; linarith [mul_nonneg hH hx]) hf
  refine (mul_le_mul_of_nonneg_left (norm_add_le (G x) (F x)) (by positivity)).trans ?_
  rw [mul_add]
  exact ((add_le_add he hv).trans (TestPath.two_exp Y)).trans_eq (by unfold Y; congr 1; ring)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Annular.Growth
section -- module Hilbert16.Transfer.Annular.Disc
noncomputable section
namespace Hilbert16.Maximum
open Metric Complex CauchyGreen Set Filter Topology
variable {u R : ℝ} {z : ℂ}
public def quadratic (u R : ℝ) (w : ℂ) := (w-(u:ℂ))^2 - (R:ℂ)^2
lemma sphere_quadratic (hz : z ∈ sphere (u:ℂ) R) : ‖quadratic u R z‖ = 2*R * |z.im| := by
  have ht : ‖z-(u:ℂ)‖ = R := by simpa [dist_eq_norm] using hz
  have he : quadratic u R z = (z-u)*((2:ℂ)*I*z.im) := by
    have hh : (z-u)*starRingEnd ℂ (z-u) = (R:ℂ)^2 := by
      rw [mul_conj,normSq_eq_norm_sq,ht,ofReal_pow]
    unfold quadratic
    rw [← hh,pow_two,← mul_sub]
    congr 1
    apply Complex.ext <;> simp
    ring
  rw [he,norm_mul,ht,norm_mul,norm_mul,norm_I,norm_real,Real.norm_eq_abs]
  norm_num; ring
lemma lower_quadratic (R : ℝ) (z : ℂ) : R^2 ≤ ‖quadratic z.re R z‖ := by
  have he : quadratic z.re R z = (-z.im^2-R^2:ℝ) := by
    unfold quadratic
    rw [show z-(z.re:ℂ) = z.im*I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm,mul_pow,I_sq]
    push_cast; ring
  rw [he,norm_real,Real.norm_eq_abs]
  linarith [neg_le_abs (-z.im^2-R^2),sq_nonneg z.im]
lemma upper_quadratic (hR : R ≤ 1) (hz : z ∈ closedBall (u:ℂ) R) : ‖quadratic u R z‖ ≤ 2 := by
  have ht : ‖z-(u:ℂ)‖ ≤ R := by simpa [dist_eq_norm] using hz
  have hp := (norm_nonneg _).trans ht
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_pow,norm_real,Real.norm_of_nonneg hp]
  linarith [pow_le_one₀ (norm_nonneg _) (ht.trans hR) (n := 2),pow_le_one₀ hp hR (n := 2)]
public def discLoss := 6*correctionConstant*Real.exp 2
lemma discLoss_pos : 0 ≤ discLoss := by unfold discLoss; have := correctionConstant_nonneg; positivity
theorem remove_height {G : ℂ → ℂ} {C : ℝ} (hp : 0 < R) (hr : R ≤ 1)
    (hg : ∀ w ∈ closedBall (z.re:ℂ) R, ContDiffAt ℝ 1 G w ∧ ‖dbar G w‖ ≤ 1)
    (N : ℕ) (hf : ∀ w ∈ sphere (z.re:ℂ) R, |w.im|^N * ‖G w‖ ≤ C) (hz : |z.im| ≤ R) :
    (R^2)^N * ‖G z‖ ≤ 2^N * (C + discLoss) := by
  let u := z.re
  let W := fun w => quadratic u R w ^ N
  let F := W * G
  let Ω := ball (u:ℂ) R
  have ha (w) : AnalyticAt ℂ W w := by unfold W quadratic; fun_prop
  have hh (w) (hw : w ∈ closedBall (u:ℂ) R) : ContDiffAt ℝ 1 F w :=
    ((ha w).restrictScalars.contDiffAt).mul (hg _ hw).1
  have hb (w : ℂ) (hw : w ∈ Ω) : u-1 < w.re ∧ w.re < u+1 ∧ |w.im| < 1 := by
    have ht : ‖w-(u:ℂ)‖ < 1 := (by simpa only [Ω,mem_ball,dist_eq_norm] using hw : ‖w-(u:ℂ)‖ < R).trans_le hr
    have ht' := (abs_re_le_norm _).trans_lt ht
    rw [sub_re,ofReal_re,abs_lt] at ht'
    exact ⟨by linarith [ht'.1],by linarith [ht'.2],by simpa using (abs_im_le_norm _).trans_lt ht⟩
  have hzc : z ∈ closure Ω := by
    rw [show closure Ω=closedBall (z.re:ℂ) R from closure_ball _ hp.ne',mem_closedBall,dist_eq_norm,
      show z-(z.re:ℂ) = z.im*I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]
    simpa using hz
  have hd := bounded_corrected (Ω := Ω) (G := F) (W := fun _ => 0) (M := 2^N*Real.exp (u+1)) (w := 2)
    (C := 2^N*C) (b := u-1) isBounded_ball isOpen_ball (by norm_num)
    (fun w hw => ⟨(hb w hw).1,by linarith [(hb w hw).2.2]⟩)
    ⟨differentiableOn_const _,continuousOn_const⟩
    (fun w hw => (hh _ (ball_subset_closedBall hw)).contDiffWithinAt)
    (fun w hw => (hh _ (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt)
    (by positivity) (by
      intro w hw
      have ho := ball_subset_closedBall hw
      have h₁ := (ha w).differentiableAt
      have h₂ := (hg w ho).1.differentiableAt one_ne_zero
      change Real.exp 0 * ‖dbar (fun v => W v * G v) w‖ ≤ _
      rw [Real.exp_zero,one_mul,dbar_mul (h₁.restrictScalars ℝ) h₂,dbar_eq_zero h₁,
        mul_zero,add_zero,norm_mul]
      simp only [W,norm_pow]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (upper_quadratic hr ho) _) (hg w ho).2
        (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc,← Real.exp_add]
      gcongr
      exact Real.one_le_exp_iff.mpr (by linarith [(hb w hw).2.1])) (by
      intro w hw
      have ht := frontier_ball_subset_sphere hw
      simp only [zero_re,neg_zero,Real.exp_zero,mul_one,F,Pi.mul_apply,norm_mul,W,norm_pow,sphere_quadratic ht,mul_pow]
      rw [mul_assoc]
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le hr)) (hf w ht)
        (by positivity) (by positivity)) hzc
  simp only [zero_re,neg_zero,Real.exp_zero,mul_one,F,Pi.mul_apply,norm_mul,W,norm_pow] at hd
  refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg R) (lower_quadratic R z) N)
    (norm_nonneg _)).trans hd).trans_eq ?_
  unfold discLoss
  rw [show Real.exp 2 = Real.exp (u+1)*Real.exp (-(u-1)) by rw [← Real.exp_add]; congr 1; ring]
  ring
end Hilbert16.Maximum
end
end -- module Hilbert16.Transfer.Annular.Disc
section -- module Hilbert16.Transfer.Annular.Radius
noncomputable section
namespace Hilbert16.Defects.Rate
open Set
variable {a u v : ℝ} (g : Rate (Ici a))
public def radius (g : Rate (Ici a)) (u : ℝ) := 1/(64*g.val u^2)
lemma radius_pos (h : a ≤ u) : 0 < g.radius u := by unfold radius; have := g.pos h; positivity
lemma radius_one (h : a ≤ u) : g.radius u ≤ 1 := by
  unfold radius
  have := g.pos h
  rw [div_le_one (by positivity)]
  nlinarith [g.large _ h]
lemma radius_local (hu : a ≤ u) (hv : a ≤ v) (h : v-u ≤ g.radius u) : g.val v ≤ g.val u+1 := by
  rcases le_total v u with h'|h'
  · linarith [g.mono (convex_Ici _) hv hu h']
  have hm := abs_difference_le (C := 1) h' (fun x hx => (g.first _ (hu.trans hx.1)).inv (g.pos (hu.trans hx.1)).ne')
    (fun x hx => by
      have hp := g.pos (hu.trans hx.1)
      rw [abs_div,abs_neg,abs_of_pos (g.speed_pos (hu.trans hx.1)),abs_of_pos (sq_pos_of_pos hp),div_le_one (sq_pos_of_pos hp)]
      exact g.upper_sq (hu.trans hx.1))
  have hp := g.pos hu
  have hq := g.pos hv
  have he : 1/(g.val u+1) ≤ 1/g.val u-g.radius u := by
    unfold radius
    field_simp
    nlinarith [g.large _ hu]
  apply (one_div_le_one_div (by linarith) hq).mp
  simp only [Pi.inv_apply,← one_div,one_mul] at hm
  linarith [(abs_le.mp hm).1]
lemma local_speed (hu : a ≤ u) (hv : a ≤ v) (h : v-u ≤ g.radius u) : g.radius u*g.speed v ≤ 1/16 := by
  have hv' := g.radius_local hu hv h
  have he : g.val v ^ 2 ≤ (2*g.val u)^2 := pow_le_pow_left₀ (g.pos hv).le (by linarith [g.large _ hu]) _
  refine (mul_le_mul_of_nonneg_left ((g.upper_sq hv).trans he) (g.radius_pos hu).le).trans_eq ?_
  unfold radius
  have := g.pos hu
  field_simp; ring
end Hilbert16.Defects.Rate
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
open Metric
lemma small_core (hu : -B ≤ z.re) (hz : D.breadth i z < 1/4) : z ∈ D.core i 1 := by
  let W := L.innerLevel a b i B 1 z.re
  have hl := D.levels i ⟨one_pos,le_rfl⟩
  have hw : 0 < W := hl.pos _ hu
  let w := point z.re W
  have he : w.re = z.re := by simp [w]
  have hi : |w.im| = W := by simp [w,abs_of_pos hw]
  have hc : |w.im| = L.innerLevel a b i B 1 w.re := by rwa [he]
  have hc' := hl.edge w ⟨he.symm ▸ hu,hc.le⟩ hc
  have hh := hz.trans_le (D.collar_breadth (by rwa [he]) le_rfl hc')
  rw [breadth,breadth,he,hi] at hh
  exact ⟨hu,(lt_of_mul_lt_mul_right hh (D.rate_pos i hu).le).le⟩
lemma near_center (hu : -B ≤ z.re) (hv : D.breadth i z ≤ 1/8) :
    z ∈ D.zone i ∧ D.scale i z.re / 4 ≤ (D.Z i z).re ∧ (D.Z i z).re ≤ 2*D.scale i z.re := by
  have hh := (D.core_iff ⟨one_pos,le_rfl⟩).mp (D.small_core (i := i) hu (by linarith))
  have hs := D.strip i z hh.1
  have ht : (1:ℝ)/2 ≤ Real.cos (L.path a b i z).im := by
    have hg := (cos_right_angle (abs_nonneg _) hh.1.2.2).1
    rw [Real.cos_abs] at hg
    unfold breadth at hv
    linarith [hs.phase,Real.pi_gt_three]
  have hm := hs.amplitude
  have ho : 0 < D.scale i z.re := Real.exp_pos _
  change D.scale i z.re/2*Real.cos _ ≤ (D.Z i z).re ∧ (D.Z i z).re ≤ 2*D.scale i z.re*Real.cos _ at hm
  have hq : D.scale i z.re/4 ≤ (D.Z i z).re := by linarith [mul_le_mul_of_nonneg_left ht ho.le,hm.1]
  exact ⟨D.zone_of hh.1 (le_trans (by change 0 ≤ (D.Z i z).re/2; linarith)
    (hs.lower p D.exponent hh.2)),hq,hm.2.trans (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))⟩
theorem disc_inside {u c : ℝ} (hc : -B ≤ c) (hu : c+1 ≤ u)
    (hz : z ∈ closedBall (u:ℂ) ((D.logRate i).radius u)) :
    c ≤ z.re ∧ z ∈ D.zone i ∧ (D.Z i z).re ≤ 2*Real.exp 1*D.scale i u := by
  let g := D.logRate i
  have hp : -B ≤ u := by linarith
  have hv : ‖z-(u:ℂ)‖ ≤ g.radius u := by simpa [dist_eq_norm] using hz
  have hr := (Complex.abs_re_le_norm _).trans hv
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hr
  have hh : c ≤ z.re := by linarith [g.radius_one hp,hr.1]
  have hx := hc.trans hh
  have ht : |z.im| ≤ g.radius u := by simpa using (Complex.abs_im_le_norm _).trans hv
  have he := (mul_le_mul_of_nonneg_right ht (g.speed_pos hx).le).trans (g.local_speed hp hx hr.2)
  have hf := D.near_center (i := i) hx (he.trans (by norm_num))
  refine ⟨hh,hf.1,hf.2.2.trans ?_⟩
  have hk := Real.exp_le_exp.mpr (g.radius_local hp hx hr.2)
  rw [Real.exp_add] at hk
  change D.scale i z.re ≤ D.scale i u * Real.exp 1 at hk
  linarith
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Transfer.Annular.Radius
section -- module Hilbert16.Transfer.Annular.Upgrade
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
open Metric
variable {G : ℂ → ℂ} {c H K : ℝ}
public def upgradeC (H : ℝ) := 8*Real.exp 1*H+1
public def upgradeK (N : ℕ) (K : ℝ) := K+Real.log (2^N*(1+Maximum.discLoss))
lemma upgradeC_le (h : 0 ≤ H) : H+1 ≤ upgradeC H := by
  unfold upgradeC
  linarith [mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ)≤1)) h]
lemma upgradeK_le (N : ℕ) (K : ℝ) : K ≤ upgradeK N K := by
  apply le_add_of_nonneg_right
  apply Real.log_nonneg
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [Maximum.discLoss_pos])
theorem upgrade (hc : -B ≤ c) (hH : 0 ≤ H) (hK : 0 ≤ K) (N : ℕ)
    (hs : ∀ w ∈ D.zone i, c ≤ w.re → ContDiffAt ℝ 1 G w ∧ ‖CauchyGreen.dbar G w‖ ≤ 1)
    (hg : ∀ w ∈ D.zone i, c ≤ w.re → |w.im|^N * ‖G w‖ ≤ Real.exp (H*(D.Z i w).re+K))
    (hz : z ∈ D.zone i) (hu : c+1 ≤ z.re)
    (hR : 1 ≤ ((D.logRate i).radius z.re ^ 2)^N * Real.exp (D.Z i z).re) :
    ‖G z‖ ≤ Real.exp (upgradeC H * (D.Z i z).re + upgradeK N K) := by
  let R := (D.logRate i).radius z.re
  let X := (D.Z i z).re
  have hx : 0 ≤ X := D.nonneg (D.zone_sector i hz)
  have hh : -B ≤ z.re := by linarith
  have hp : 0 < R := (D.logRate i).radius_pos hh
  have hr : R ≤ 1 := (D.logRate i).radius_one hh
  have hi : ‖G z‖ ≤ Real.exp X * ((R^2)^N * ‖G z‖) := by
    change 1 ≤ (R^2)^N * Real.exp X at hR
    linarith only [mul_le_mul_of_nonneg_right hR (norm_nonneg (G z))]
  by_cases he : |z.im| ≤ R
  swap
  · have hb : (R^2)^N ≤ |z.im|^N := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
    have hv := (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (hg z hz (by linarith))
    refine (hi.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    change X+(H*X+K) ≤ upgradeC H*X+upgradeK N K
    linarith [mul_le_mul_of_nonneg_right (upgradeC_le hH) hx,upgradeK_le N K]
  have hd := (mul_le_mul_of_nonneg_right he ((D.logRate i).speed_pos hh).le).trans
    ((D.logRate i).local_speed hh hh (by rw [sub_self]; exact hp.le))
  have ht : D.scale i z.re ≤ 4*X := by
    have := (D.near_center (i := i) hh (hd.trans (by norm_num))).2.1
    unfold X; linarith
  let Y := 8*Real.exp 1*H*X+K
  have hb : 1 ≤ Real.exp Y := Real.one_le_exp (by unfold Y; positivity)
  have hv (w) (hw : w ∈ closedBall (z.re:ℂ) R) := D.disc_inside (i := i) hc hu hw
  have hm := Maximum.remove_height (C := Real.exp Y) hp hr (fun w hw => hs w (hv w hw).2.1 (hv w hw).1)
    N (by
      intro w hw
      obtain ⟨h₁,h₂,h₃⟩ := hv w (sphere_subset_closedBall hw)
      refine (hg w h₂ h₁).trans (Real.exp_le_exp.mpr ?_)
      unfold Y
      have hg' := h₃.trans (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*Real.exp 1 by positivity))
      linarith only [mul_le_mul_of_nonneg_left hg' hH]) he
  have hD := Maximum.discLoss_pos
  calc
    _ ≤ Real.exp X * (2^N * (Real.exp Y + Maximum.discLoss)) := hi.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    _ ≤ Real.exp X * (2^N * (Real.exp Y * (1+Maximum.discLoss))) := by
      gcongr
      linarith [mul_le_mul_of_nonneg_right hb hD]
    _ = _ := by
      rw [show upgradeC H*(D.Z i z).re+upgradeK N K = X+Y+Real.log (2^N*(1+Maximum.discLoss)) by
        unfold upgradeC upgradeK X Y; ring,Real.exp_add (X+Y),Real.exp_add X Y,Real.exp_log (by positivity)]
      ring
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Transfer.Annular.Upgrade
section -- module Hilbert16.Transfer.Annular.Guard
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
lemma sector_outer (hz : z ∈ D.sector i) : z ∈ (D.band i).O := by
  rw [D.outer]
  have hm := (D.shape i).at_height hz.1
  have hh := (D.strip_mem hz).2
  have ht := (hm.turn.compare rightAngle_mem ⟨abs_nonneg _,hh⟩).1
  rw [(D.shape i).phase_even hz.1 hh,Layout.phase,point_re_im] at ht
  exact ⟨by linarith [hz.1],(ht.mp hz.2.2).trans_lt (hm.interval.2.2.trans_le hm.turn.end_le)⟩
public def guard (i : Fin (n+1)) (z : ℂ) := (16 * (D.band i).ψ z ^ 2)⁻¹
lemma guard_norm (i z) : ‖D.guard i z‖ = (16 * ‖(D.band i).ψ z‖^2)⁻¹ := by
  rw [guard,norm_inv,norm_mul,norm_pow]; norm_num
lemma guard_base (hz : z ∈ D.sector i) :
    1 ≤ 16 * ‖(D.band i).ψ z‖^2 ∧ 4*L.rate a b i z.re ≤ 16 * ‖(D.band i).ψ z‖^2 ∧
    ‖(D.band i).ψ z‖ ≤ 4 * L.rate a b i z.re := by
  have h := D.strip i z hz
  let X := L.realPath a b i z.re
  let w := (D.band i).ψ z
  have herr := (D.band i).log_error (D.sector_outer hz)
  rw [D.log] at herr
  have hr := (Complex.abs_re_le_norm _).trans herr
  have hj := (Complex.abs_im_le_norm _).trans herr
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hj
  have he : |w.re-X| ≤ 2 := by
    unfold w X
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp h.real_error).1,(abs_le.mp h.real_error).2]
  have ht : 16 ≤ X := (D.rates _ _ hz.1).large
  have hi : |w.im| ≤ 3 := by
    unfold w
    linarith [hz.2.2,Real.pi_le_four,abs_sub_abs_le_abs_sub ((D.band i).ψ z).im (L.path a b i z).im]
  have hw : 0 ≤ w.re := by linarith [(abs_le.mp he).1]
  have hp : X/2 ≤ ‖w‖ := by linarith [(abs_le.mp he).1,Complex.abs_re_le_norm w,le_abs_self w.re]
  have hu := norm_add_le (w.re:ℂ) ((w.im:ℂ)*Complex.I)
  rw [Complex.re_add_im,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hw,Real.norm_eq_abs,Complex.norm_I,mul_one] at hu
  have hl : X/2 ≤ L.rate a b i z.re := (D.rates _ _ hz.1).lower
  have hh : L.rate a b i z.re ≤ X^2 := (D.logRate _).upper_sq hz.1
  change 1 ≤ 16*‖w‖^2 ∧ _ ≤ 16*‖w‖^2 ∧ ‖w‖ ≤ _
  have ho := pow_le_pow_left₀ (by linarith : 0 ≤ X/2) hp 2
  exact ⟨by nlinarith,by linarith,by linarith [(abs_le.mp he).2]⟩
lemma guard_inner (hz : z ∈ D.sector i) :
    ‖D.guard i z‖ ≤ 1 ∧ |z.im|^2 ≤ 1024*‖D.guard i z‖ := by
  obtain ⟨h,h',h''⟩ := D.guard_base hz
  rw [D.guard_norm,inv_le_one₀ (by linarith),← div_eq_mul_inv,le_div_iff₀ (by linarith)]
  have ht : |z.im| * ‖(D.band i).ψ z‖ ≤ 8 := by linarith [mul_le_mul_of_nonneg_left h'' (abs_nonneg z.im),hz.2.1]
  exact ⟨h,by linarith [pow_le_pow_left₀ (by positivity) ht 2]⟩
lemma guard_hol (hz : z ∈ D.zone i) : AnalyticAt ℂ (D.guard i) z := by
  let P := D.band i
  have h := (D.guard_base (D.zone_sector _ hz)).1
  have hn : (D.band i).ψ z ≠ 0 := by rintro he; rw [he,norm_zero] at h; norm_num at h
  have ha := P.log_smooth.2.analyticAt (P.innerOpen.mem_nhds (P.W_inner hz))
  exact (analyticAt_const.mul (ha.pow 2)).inv (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
lemma guard_outer (hs : z ∈ D.sector i) (hz : z ∈ D.rim i) : ‖D.guard i z‖ ≤ |z.im| := by
  obtain ⟨h,h',_⟩ := D.guard_base hs
  have he := D.rim_breadth hz
  rw [D.guard_norm,← one_div,div_le_iff₀ (by linarith)]
  unfold breadth at he
  linarith [mul_le_mul_of_nonneg_left h' (abs_nonneg z.im)]
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Transfer.Annular.Guard
section -- module Hilbert16.Transfer.Annular.Bound
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}
lemma radius_bound (i k) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.zone i),
      1 ≤ ((T.D x.1).logRate i).radius x.2.re ^ N * Real.exp (ε*T.re i x) := by
  have ht := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp (64^N/ε) (2*N) (by norm_num : (0:ℝ)<1/2))
  filter_upwards [T.re_exp i k,ht,T.here _ _] with x hx ht hu
  have hh := ((T.D x.1).logRate i).pos ((T.back _ _).le.trans hu.2)
  change 0 < T.val i x at hh
  change 1 ≤ (1/(64*T.val i x^2))^N * Real.exp (ε*T.re i x)
  rw [one_div,inv_pow,le_inv_mul_iff₀ (by positivity),mul_one,mul_pow,← pow_mul]
  rw [div_mul_eq_mul_div,div_le_iff₀ he,one_div_mul_eq_div] at ht
  linarith [mul_le_mul_of_nonneg_right hx he.le,Real.add_one_le_exp (ε*T.re i x)]
lemma height_bound (i k) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.zone i), 1/8 ≤ (T.D x.1).breadth i x.2 →
      1 ≤ |x.2.im|^N * Real.exp (ε*T.re i x) := by
  filter_upwards [T.radius_bound i k N he,T.here _ _] with x hx hu hv
  let D := T.D x.1
  let g := D.logRate i
  have hh := (T.back _ _).le.trans hu.2
  have hp := g.radius_pos hh
  have hd := g.local_speed hh hh (by rw [sub_self]; exact hp.le)
  have ha : g.radius x.2.re ≤ |x.2.im| := by
    apply le_of_mul_le_mul_right _ (g.speed_pos hh)
    exact hd.trans ((by norm_num : (1:ℝ)/16 ≤ 1/8).trans hv)
  exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha _) (Real.exp_pos _).le)
lemma height_collar [m.NeBot] (i k N) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ x in T.points k (T.collar i ε), 1 ≤ |x.2.im|^N * Real.exp (δ*T.re i x) := by
  filter_upwards [(T.height_bound i k N hd).filter_mono (T.collar_zone i k he),T.here _ _] with x hx hu
  exact hx ((by norm_num : (1:ℝ)/8 ≤ 1/4).trans ((T.D x.1).collar_breadth ((T.back _ _).le.trans hu.2) he.2 hu.1))
omit T in
lemma spend_height {a b u v : ℝ} (h : 0 ≤ v) (h₁ : 1 ≤ u*Real.exp a) (h₂ : u*v ≤ Real.exp b) :
    v ≤ Real.exp (b+a) := by
  rw [Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right h₁ h,mul_le_mul_of_nonneg_right h₂ (Real.exp_pos a).le]
variable {T}
lemma PoleGrowth.self [m.NeBot] (h : T.PoleGrowth i k O G)
    (he : ε ∈ Ioc (0:ℝ) 1) (ho : T.points k (T.collar i ε) ≤ T.points k O) :
    T.Growth i k (T.collar i ε) G := by
  obtain ⟨N,H,hH,K,hK,h⟩ := h
  refine ⟨H+1,by positivity,K,hK,?_⟩
  filter_upwards [h.filter_mono ho,T.height_collar i k N he one_pos] with x hx ht
  refine (spend_height (norm_nonneg _) ht hx).trans_eq ?_
  unfold re; congr 1; ring
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Annular.Bound
section -- module Hilbert16.Transfer.Annular.Costs
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}
variable [m.NeBot]
lemma height_cost_inner (hj : j ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (k N) :
    ∀ᶠ x in T.points k (T.annulus (prev j)), (T.D x.1).breadth (prev j) x.2 ≤ 1/8 →
      ∀ W, (T.D x.1).Allowed (prev j) ε x.2 W → 1 ≤ |x.2.im|^N * Real.exp (r*W) := by
  let i := prev j
  let b := Defects.exponent T.M (1/4) 1
  let c := min 1 b
  have hp : 0 < c := lt_min one_pos (Defects.exponent_pos _ _ _)
  obtain ⟨K,_,hK⟩ := T.request he.1 0
  have h := T.compare hj he hK (by norm_num : (0:ℝ) < 1/4) one_pos (le_refl 0) hr (le_refl 0)
  let O := T.annulus i
  have hh := (T.val_large j k O).eventually (Defects.poly_exp (4*4^N) (2*N) hp)
  filter_upwards [(T.anchor k O).eventually h,T.here _ _,hh] with x hm hx hpoly hv W hW
  let D := T.D x.1
  have hu := (T.back k _).le.trans hx.2
  have hz := (T.stage_mono (Nat.zero_le k) _).trans hx.2
  obtain ⟨X,H⟩ := hm _ hz _ hW
  let F := T.val i x
  let G := T.val j x
  have hb : Real.exp F/4 ≤ T.re i x := (D.near_center hu hv).2.1
  have hf : 0 ≤ F := (D.logRate _).pos hu |>.le
  have hg : 0 ≤ G-F := (D.gapRate (prev_lt hj)).pos hu |>.le
  have ht : T.re i x*Real.exp (b*(G-F)) ≤ r*W :=
    H.central x.2.re (by simpa using hz) (Real.exp F/4) (by change 1/4*Real.exp F ≤ _; linarith)
      (by rw [one_mul]; exact hb)
  have hv' : (4*G^2)^N ≤ Real.exp (r*W) := by
    have hd : Real.exp (c*G) ≤ Real.exp F * Real.exp (b*(G-F)) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right (show c ≤ 1 from min_le_left _ _) hf,
        mul_le_mul_of_nonneg_right (show c ≤ b from min_le_right _ _) hg]
    have hn := mul_le_mul_of_nonneg_right hb (Real.exp_pos (b*(G-F))).le
    rw [mul_pow,← pow_mul]
    change 4*4^N*G^(2*N) ≤ Real.exp (c*G) at hpoly
    linarith [Real.add_one_le_exp (r*W)]
  have he' := hx.1.2 j (prev_lt hj)
  change (1:ℝ)/4 ≤ |x.2.im| * (D.logRate j).speed x.2.re at he'
  have hD : (D.logRate j).speed x.2.re ≤ G^2 := (D.logRate _).upper_sq hu
  have hm : 1 ≤ |x.2.im| * (4*G^2) := by linarith [mul_le_mul_of_nonneg_left hD (abs_nonneg x.2.im)]
  calc
    _ ≤ (|x.2.im| * (4*G^2))^N := one_le_pow₀ hm
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hv' (by positivity)
theorem height_cost (i k N) (he : ε ∈ Ioc (0:ℝ) 1) (hr : 0 < r) :
    ∀ᶠ x in T.points k (T.annulus i), ∀ W, (T.D x.1).Allowed i ε x.2 W →
      1 ≤ |x.2.im|^N * Real.exp (r*W) := by
  by_cases hi : i = Fin.last n
  · subst i; exact Eventually.of_forall fun _ _ h => h.last.elim
  obtain ⟨j,hj,rfl⟩ := TestPath.exists_prev hi
  filter_upwards [T.height_cost_inner hj he hr k N,
    (T.height_bound _ _ N one_pos).filter_mono (T.annulus_zone (prev j) k),
    T.cost (prev j) k _ he hr zero_le_one,(T.val_large (prev j) k _).eventually_ge_atTop 0]
      with x h₁ h₂ ht hv W hW
  by_cases h : (T.D x.1).breadth (prev j) x.2 ≤ 1/8
  · exact h₁ h W hW
  have hh := (ht W hW).2.2.2
  refine (h₂ (le_of_not_ge h)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  unfold re
  linarith
variable {T}
lemma Costs.pole_mul (hg : T.Costs i k (T.annulus i) G) (hf : T.PoleGrowth i k (T.annulus i) F) :
    T.Costs i k (T.annulus i) (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨N,C,hc,K,hk,hf⟩ := hf
  have hq : 0 < r/4 := by positivity
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k _ he hq (add_nonneg hc hk),T.height_cost i k N he hq,
    (T.val_large i k _).eventually_ge_atTop 0] with x hg hf ht hh hv
  rcases hg with hz | ⟨W,hW,hg⟩
  · exact .inl (by simp [hz])
  obtain ⟨_,hz,_,ht⟩ := ht W hW
  have hu := spend_height (norm_nonneg _) (hh W hW) hf
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hu hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,re]
  linarith [mul_nonneg hk hz,mul_nonneg (add_nonneg hc hk) hv]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Annular.Costs
section -- module Hilbert16.Transfer.Annular.Inner
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}
open Expansion CauchyGreen
public def guard (i : Fin (n+1)) (N : ℕ) (x : β × ℂ) := (T.D x.1).guard i x.2 ^ N
lemma guard_good [m.NeBot] (i k N) (he : ε ∈ Ioc (0:ℝ) 1) : ∀ᶠ x in T.points k (T.core i ε),
    AnalyticAt ℂ (sectionAt x.1 (T.guard i N)) x.2 ∧ ‖T.guard i N x‖ ≤ 1 :=
  ((T.here _ _).filter_mono (T.core_zone i k he)).mono fun x hx => by
    let D := T.D x.1
    obtain ⟨hh,_⟩ := D.guard_inner (D.zone_sector _ hx.1)
    exact ⟨(D.guard_hol hx.1).pow _,by rw [guard,norm_pow]; exact pow_le_one₀ (norm_nonneg _) hh⟩
variable [m.NeBot]
lemma guard_fringe (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.fringe i (3*ε)) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hh : ∀ᶠ x in T.points k (T.fringe i (3*ε)), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    T.Estimate i k (T.core i ε) (T.guard i N * T.patch i ε G F) := by
  let w := T.guard i N
  let g := T.patch i ε G F
  let V := T.core i ε
  have ht := T.nested (prev_lt hi) k (TestPath.full he)
  have ha : T.Smooth k V g := ((T.patch_at_fringe he hg.smooth hf.smooth).mono fun _ hz => hz.formula.1).filter_mono ht
  have hd := (T.patch_costs_fringe hi he hg hf.smooth hf.costs hs).restrict ht
  have hw := T.guard_good i k N (TestPath.full he)
  refine ⟨?_,?_,fun R => ?_⟩
  · filter_upwards [hw,ha] with x hw ha using hw.1.restrictScalars.contDiffAt.mul ha
  · obtain ⟨C,hC,J,hJ,hG⟩ := hg.growth
    refine ⟨C+H,by positivity,J+K+1,by positivity,?_⟩
    filter_upwards [T.here _ _,(T.here _ _).filter_mono ht,hG,hw,T.points_on hh _,
      T.core_order (prev_lt hi) (TestPath.full he) one_pos k] with x hz hv hg hw hf hh
    let D := T.D x.1
    let X := (T.Z i x).re
    let Y := (C+H)*X+(J+K)
    have hc := D.core_sector _ (TestPath.full he) hz.1
    have hx : 0 ≤ X := D.nonneg hc
    have h₁ : ‖w x‖*‖G x‖ ≤ Real.exp Y := (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans
      (hg.trans (Real.exp_le_exp.mpr (by change C*X+J ≤ Y; unfold Y; linarith [mul_nonneg hH hx])))
    rw [Pi.mul_apply,norm_mul,← add_assoc]
    refine le_trans ?_ (TestPath.two_exp Y)
    by_cases h : x.2 ∈ D.core i (3*ε)
    · have heq : T.blend i ε x = 1 := (D.blend_fringe he ((T.back _ _).trans_le hz.2) h).eq_of_nhds
      rw [T.patch_inner heq]
      exact h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hn : x.2 ∉ D.core i 1 := fun hx => h (D.core_antitone ⟨one_pos,le_rfl⟩
      (TestPath.triple_margin he) (TestPath.triple_margin he).2 hx)
    have hw' : ‖w x‖ ≤ |x.2.im|^N := by
      unfold w guard; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (D.guard_outer hc ⟨hv.1,hn⟩) _
    have h₂ : ‖w x‖*‖F x‖ ≤ Real.exp Y := ((mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans
      (hf ⟨hv.1,h⟩)).trans (Real.exp_le_exp.mpr (by
        change T.re (prev i) x ≤ 1*X at hh; unfold Y; linarith [mul_nonneg hC hx,mul_le_mul_of_nonneg_left hh hH]))
    refine (mul_le_mul_of_nonneg_left (D.patch_norm i ε (sectionAt _ G) (sectionAt _ F) _) (norm_nonneg _)).trans ?_
    rw [mul_add]; exact add_le_add h₁ h₂
  filter_upwards [hw,ha,hd.envelope R] with x hw ha hd
  change ‖dbar (fun z => sectionAt x.1 w z * sectionAt x.1 g z) x.2‖ ≤ _
  have h₁ : DifferentiableAt ℂ (sectionAt x.1 w) x.2 := hw.1.differentiableAt
  rw [dbar_mul (h₁.restrictScalars ℝ) (ha.differentiableAt one_ne_zero),dbar_eq_zero h₁,mul_zero,add_zero,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans hd
lemma patch_guard (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.rim i) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hh : ∀ᶠ x in T.points k (T.rim i), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    T.Estimate i k (T.core i ε) (T.guard i N * T.patch i ε G F) :=
  T.guard_fringe hi he hg (hf.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs hH hK
    (hh.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Annular.Inner
section -- module Hilbert16.Transfer.Annular.Patch
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}
open Expansion CauchyGreen
variable [m.NeBot]
lemma edge_fringe (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hh : ∀ᶠ x in T.points k (T.fringe i (3*ε)), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    ∀ᶠ x in T.points k (T.edge i ε),
      ‖(T.guard i N*T.patch i ε G F) x‖ ≤ Real.exp (H*T.re (prev i) x+K) := by
  have ht := (T.edge_collar k i (TestPath.full he)).trans (T.collar_rim hi k he)
  filter_upwards [hh.filter_mono ((T.edge_collar k i (TestPath.full he)).trans (T.collar_fringe hi k he)),(T.here _ _).filter_mono ht,T.here _ _] with x hx hm hu
  let D := T.D x.1
  have heq : T.blend i ε x = 0 := D.blend_edge (TestPath.full he) hu.1.1 hu.1.2
  rw [Pi.mul_apply,T.patch_outer heq,norm_mul,guard,norm_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (D.guard_outer (D.core_sector i (TestPath.full he) hu.1.1) hm.1) _) (norm_nonneg _)).trans hx
lemma patch_edge_guard (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hh : ∀ᶠ x in T.points k (T.rim i), |x.2.im|^N * ‖F x‖ ≤ Real.exp (H*T.re (prev i) x + K)) :
    ∀ᶠ x in T.points k (T.edge i ε),
      ‖(T.guard i N*T.patch i ε G F) x‖ ≤ Real.exp (H*T.re (prev i) x+K) :=
  T.edge_fringe hi he (hh.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))
section
variable (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
  (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.fringe i (3*ε)) F)
  (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
include hi he hg hf hs
lemma height_fringe :
    ∃ (N : ℕ) (H : ℝ), 0 ≤ H ∧ ∃ K ≥ 0, ∀ᶠ x in m, ∀ z ∈ T.zone (prev i) x, T.stage k x+9 ≤ z.re →
      |z.im|^N * ‖T.patch i ε G F (x,z)‖ ≤ Real.exp (H*T.re (prev i) (x,z)+K) := by
  obtain ⟨N,H,hH,K,hK,hh⟩ := hf.growth
  have h₁ := T.guard_fringe hi he hg hf hs hH hK hh
  have h₂ := T.propagate_before (prev_lt hi) (TestPath.full he) hH hK h₁ (T.edge_fringe hi he hh)
  have ht := TestPath.shiftLoss_nonneg B
  have hl : 0 ≤ Real.log (1024^N) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  refine ⟨2*N,H,hH,K+2*H+TestPath.shiftLoss B+Real.log (1024^N),by positivity,?_⟩
  filter_upwards [T.every.mp hh,h₂,T.every.mp (T.height_small (prev i) k)] with x hF hG hh z hz hu
  have hu' : T.stage k x ≤ z.re := by linarith
  let D := T.D x
  by_cases hc : z ∈ D.core i ε
  · have hp := (D.guard_inner (D.core_sector i (TestPath.full he) hc)).2
    have hw := pow_le_pow_left₀ (sq_nonneg _) hp N
    rw [← pow_mul,mul_pow,← norm_pow] at hw
    have hv := hG _ hc hu
    rw [Pi.mul_apply,norm_mul] at hv
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
    rw [← add_assoc (H*_) _ (Real.log _),Real.exp_add _ (Real.log _),Real.exp_log (by positivity),mul_comm]
    rfl
  have hn : z ∉ D.core i (3*ε) := fun h => hc (D.core_antitone (TestPath.triple_margin he)
    (TestPath.full he) (by linarith [he.1]) h)
  have heq : T.blend i ε (x,z) = 0 := (D.blend_zero (TestPath.full he) hc).eq_of_nhds
  rw [T.patch_outer heq]
  have hq := pow_le_pow_of_le_one (abs_nonneg z.im) (hh _ hz hu') (show N ≤ 2*N by omega)
  exact ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (hF _ ⟨hz,hn⟩ hu')).trans (Real.exp_le_exp.mpr (by linarith))
theorem poles_fringe : T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F) := by
  let g := T.patch i ε G F
  let V := T.zone (prev i)
  have ha : T.Smooth k V g := (T.patch_at_fringe he hg.smooth hf.smooth).mono fun _ hz => hz.formula.1
  have hd := T.patch_costs_fringe hi he hg hf.smooth hf.costs hs
  have hl := T.later (O := V) (Nat.le_succ k)
  refine ⟨ha.filter_mono hl,?_,hd.restrict hl⟩
  obtain ⟨N,H,hH,K,hK,hG⟩ := T.height_fringe hi he hg hf hs
  refine ⟨_,le_trans (by linarith) (TestPath.upgradeC_le hH),_,hK.trans (TestPath.upgradeK_le N _),T.every.mpr ?_⟩
  have hR := T.radius_bound (prev i) (k+1) (2*N) one_pos
  filter_upwards [hG,T.every.mp ha,T.every.mp (hd.envelope B),T.every.mp hR] with x hG ha hd hR z hz hu
  let D := T.D x
  have hb := T.back k x
  refine D.upgrade (i := prev i) (G := sectionAt x g) (c := T.stage k x+9) (by linarith) hH hK N ?_ hG hz ?_ ?_
  · intro w hw hc
    have hh : T.stage k x ≤ w.re := by linarith
    exact ⟨ha _ hw hh,(hd _ hw hh).trans (Real.exp_le_one_iff.mpr (by linarith))⟩
  · rw [T.shift] at hu; linarith
  simpa only [one_mul,pow_mul,re,Z] using hR z hz hu
end
variable (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
  (hg : T.Regular i k (T.core i ε) G) (hf : T.PoleRegular (prev i) k (T.rim i) F)
  (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
include hi he hg hf hs
lemma patch_height :
    ∃ (N : ℕ) (H : ℝ), 0 ≤ H ∧ ∃ K ≥ 0, ∀ᶠ x in m, ∀ z ∈ T.zone (prev i) x, T.stage k x+9 ≤ z.re →
      |z.im|^N * ‖T.patch i ε G F (x,z)‖ ≤ Real.exp (H*T.re (prev i) (x,z)+K) :=
  T.height_fringe hi he hg (hf.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs
theorem patch_poles : T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F) :=
  T.poles_fringe hi he hg (hf.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Annular.Patch
section -- module Hilbert16.Transfer.Annular.Fixed
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
open Gluing
variable {O : Set ℂ} {F G : ℂ → ℂ}
lemma moving_lift {P : ℂ → Prop} (hp : ∀ᶠ z in far O, P z) :
    ∀ᶠ x in D.moving.points 0 (fun _ => O), P x.2 := by
  obtain ⟨u,h⟩ := eventually_far.mp hp
  refine D.moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop u] with v hv z hz hu
  exact h _ hz (hv.trans ((le_max_right _ _).trans ((D.moving.stage_start 0 _).trans hu)))
variable {D}
lemma Listed.moving (h : D.Listed i O F) : D.moving.Costs i 0 (fun _ => O) (F ∘ Prod.snd) := by
  classical
  obtain ⟨ε,he,S,hs,r,hr,ht⟩ := h
  have hw := (hs.grows he).weaken (half_lt_self hr) (S.card:ℝ)
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [D.moving_lift hs,D.moving_lift ht,D.moving_lift hw] with x hs ht hw
  by_cases hh : F x.2 = 0
  · exact .inl hh
  have hp := norm_pos_iff.mpr hh
  have ha : S.Nonempty := by
    by_contra! hn
    simp [hn,Gluing.envelope] at ht
    contradiction
  obtain ⟨t,ht',hv⟩ := Finset.exists_max_image S (fun t => t.bound (r/2) x.2) ha
  have hf : ‖F x.2‖ ≤ t.bound (r/2) x.2 := by
    have hb := Finset.sum_le_sum (s := S) (fun s hh => hv s hh)
    rw [Finset.sum_const,nsmul_eq_mul] at hb
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha.card_pos : (0:ℝ)<S.card)
    exact ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hw).trans hb
  have hc : x.2 ∈ t.support := by
    by_contra hj
    rw [Term.bound,indicator_of_notMem hj] at hf
    linarith
  rw [Term.bound,indicator_of_mem hc] at hf
  exact .inr ⟨_,hs t ht' hc,hf⟩
lemma Regular.moving (h : D.Regular i O G) :
    D.moving.Regular i 0 (fun _ => O) (G ∘ Prod.snd) := by
  obtain ⟨C,hC,K,hK,hg⟩ := h.growth
  exact ⟨D.moving_lift h.smooth,⟨C,hC,K,hK,D.moving_lift hg⟩,h.defects.moving⟩
theorem patch_poles (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : D.Regular i (D.core i ε) G)
    (hf : D.moving.PoleRegular (prev i) 0 (D.moving.rim i) (F ∘ Prod.snd))
    (hs : Expansion.Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F)) :
    D.Regular (prev i) (D.zone (prev i)) (D.patch i ε G F) := by
  obtain ⟨c,hc,K,hs⟩ := hs
  have ht := D.moving.patch_poles hi he hg.moving hf ⟨c,hc,K,D.moving_lift hs⟩
  obtain ⟨x,hx⟩ := ht.fixed.exists
  exact hx
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Transfer.Annular.Fixed
section -- module Hilbert16.Transfer.Annular.Transfer
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}
open Expansion
variable [m.NeBot] {T}
theorem PoleGrowth.lower (hg : T.PoleGrowth j k O G) (hj : j < i)
    (he : ε ∈ Ioc (0:ℝ) 1) (ho : T.points k (T.collar i ε) ≤ T.points k O) :
    Subexponential (T.points k (T.collar i ε)) (T.re i) G := by
  obtain ⟨N,C,hC,K,_,hg⟩ := hg
  intro c hc
  have hw : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  let δ := (c/2)/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ c/2 := by unfold δ; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht := (T.core_order hj hw hd k).filter_mono (T.collar_core i k he)
  have hs := T.collar_zone i k he
  refine ⟨K,?_⟩
  filter_upwards [hg.filter_mono ho,ht,((T.re_large i k).eventually_ge_atTop 0).filter_mono hs,
    T.height_collar i k N he (half_pos hc)] with x hg ht hv hh
  refine (spend_height (norm_nonneg _) hh hg).trans (Real.exp_le_exp.mpr ?_)
  change T.re j x ≤ δ*T.re i x at ht
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_right hδ hv]
lemma PoleGrowth.rim (hg : T.PoleGrowth (prev i) k (T.rim i) G) (hi : i ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, Subexponential (T.points k (T.collar i ε)) (T.V i) G := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε he c hc
  obtain ⟨K,hK⟩ := hg.lower (prev_lt hi) (TestPath.full he) (T.collar_rim hi k he) c hc
  refine ⟨K,?_⟩
  filter_upwards [hK,T.collar_size i k ε] with x hx hv
  have hh : T.re i x ≤ T.V i x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
  exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hh hc.le]))
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
variable {F : ℂ → ℂ}
lemma outer_poles (hi : i ≠ 0) (hg : D.moving.PoleGrowth (prev i) 0 (D.moving.rim i) (F ∘ Prod.snd)) :
    ∀ᶠ ε in 𝓝[>] 0, Expansion.Subexponential ((D.collarData i).collars.points ε) (D.collarData i).collars.V F := by
  filter_upwards [hg.rim hi] with ε he c hc
  obtain ⟨K,hK⟩ := he c hc
  obtain ⟨x,hx⟩ := (D.moving.fixed hK).exists
  exact ⟨K,hx⟩
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Transfer.Annular.Transfer
section -- module Hilbert16.Transfer.Annular.Row
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}
open CauchyGreen
public structure RowRegular (i : Fin (n+1)) (G : β × ℂ → ℂ) : Prop where
  pole : T.PoleRegular i 0 (T.annulus i) G
  outer : i = Fin.last n → T.Growth i 0 (T.annulus i) G
variable {T}
lemma Regular.row_of (h : T.Regular i 0 (T.annulus i) G) : T.RowRegular i G :=
  ⟨h.pole,fun _ => h.growth⟩
lemma Regular.row (h : T.Regular i 0 (T.zone i) G) : T.RowRegular i G :=
  (h.restrict (T.annulus_zone i 0)).row_of
lemma PoleRegular.row (h : T.PoleRegular i 0 (T.annulus i) G) (hi : i ≠ Fin.last n) : T.RowRegular i G :=
  ⟨h,fun ht => (hi ht).elim⟩
lemma RowRegular.whole (h : T.RowRegular (Fin.last n) G) : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) G := by
  rw [← T.annulus_last]
  exact ⟨h.pole.smooth,h.outer rfl,h.pole.costs⟩
lemma RowRegular.zero : T.RowRegular i 0 := Regular.zero.row
lemma PoleRegular.of_hol (ha : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 G) x.2)
    (hg : T.PoleGrowth i k O G) : T.PoleRegular i k O G :=
  ⟨ha.mono fun _ hz => hz.restrictScalars.contDiffAt,hg,Costs.zero (ha.mono fun _ hz => dbar_eq_zero hz.differentiableAt)⟩
variable [m.NeBot]
lemma RowRegular.add (hg : T.RowRegular i G) (hf : T.RowRegular i F) : T.RowRegular i (G+F) := by
  refine ⟨⟨?_,hg.pole.growth.add hf.pole.growth (T.annulus_zone i 0),(hg.pole.costs.add hf.pole.costs).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.add hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_add (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hg.outer hi).add (hf.outer hi) (((T.re_large _ _).eventually_ge_atTop 0).filter_mono (T.annulus_zone _ _))
lemma RowRegular.mul (hg : T.RowRegular i G) (hf : T.RowRegular i F) : T.RowRegular i (G*F) := by
  refine ⟨⟨?_,hg.pole.growth.mul hf.pole.growth,
    ((hf.pole.costs.pole_mul hg.pole.growth).add (hg.pole.costs.pole_mul hf.pole.growth)).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.mul hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_mul (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hf.outer hi).mul (hg.outer hi)
lemma RowRegular.sum {ι : Type} {s : Finset ι} {g : ι → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.RowRegular i (g j)) : T.RowRegular i (∑ j ∈ s,g j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Annular.Row
section -- module Hilbert16.Transfer.Tree.Fits
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
public def point (ord : β × ℂ → Y) (x : β × ℂ) : Point n Y := (fun i => T.Z i x,ord x)
public def eval (ord : β × ℂ → Y) (V : Point n Y → ℂ) (x : β × ℂ) := V (T.point ord x)
public def partialSum (ord : β × ℂ → Y) (i : Fin (n+1)) (I : Finset ℝ) (H : ℝ → Tree n Y q) :=
  ∑ t ∈ I, Expansion.weight (T.Z i) (-t) * T.eval ord (H t).root
public def FitsOn (R : Fin (n+1) → (β × ℂ → ℂ) → Prop) {q : ℕ} (ord : β × ℂ → Y) : Tree n Y q → (q ≤ n+1) → Prop
  | .pair _, _ => True
  | .step V S H, h =>
    R (top h) (T.eval ord V) ∧
    (∀ t, FitsOn R ord (H t) ((Nat.le_succ _).trans h)) ∧
    ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
      (T.eval ord V - T.partialSum ord (top h) (S.cut d) H) d
/-- Annular intermediate growth, ordinary growth at full depth. -/
public abbrev Fits {q : ℕ} (ord : β × ℂ → Y) := T.FitsOn (q := q) T.RowRegular ord
/-- The whole-zone version for models with no intermediate poles. -/
public abbrev WholeFits {q : ℕ} (ord : β × ℂ → Y) := T.FitsOn (q := q) (fun i => T.Regular i 0 (T.zone i)) ord
lemma WholeFits.fits {T : L.Moving m A B U p drift} {V : Tree n Y q} {h : q ≤ n+1}
    (hv : T.WholeFits ord V h) : T.Fits ord V h := by
  induction V with
  | pair => trivial
  | step V S H ih => exact ⟨hv.1.row,fun t => ih t (hv.2.1 t),hv.2.2⟩
@[simp] lemma eval_zero : T.eval ord (0 : Point n Y → ℂ) = 0 := rfl
lemma fits_zero (ord : β × ℂ → Y) (hq : q ≤ n+1) : T.Fits ord (0 : Tree n Y q) hq := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨RowRegular.zero,fun _ => ih _,fun d ε _ => ⟨0,?_⟩⟩
    simp [partialSum,Real.exp_nonneg]
public def bands (ord : β × ℂ → Y) (J : Set Y) (V : Tree n Y q) : β → TestPath.Bands (J → ℂ) :=
  fun x => V.bands J (fun w => T.point ord (x,w))
lemma rows_raw (V : Tree n Y q) (J : Set Y) (w) :
    raw (T.bands ord J V) w = T.eval ord (V.rows w) := rfl
lemma off_cut (h : ∀ t ∉ S.set, H t = 0) {d : ℝ} {I : Finset ℝ} (hs : S.cut d ⊆ I)
    (hi : ∀ t ∈ I, t ≤ d) : T.partialSum ord i (S.cut d) H = T.partialSum ord i I H := by
  refine Finset.sum_subset hs fun t ht hn => ?_
  have h' : t ∉ S.set := fun h' => hn (Support.mem_cut.mpr ⟨h',hi _ ht⟩)
  simp [h t h']
variable {T}
lemma Fits.row {V : Tree n Y (q+1)} (h : T.Fits ord V hq) :
    T.RowRegular (top hq) (T.eval ord V.root) := by
  cases V
  exact h.1
lemma Fits.regular {V : Tree n Y (n+1)} (h : T.Fits ord V le_rfl) :
    T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) (T.eval ord V.root) :=
  h.row.whole
lemma Fits.rim {V : Tree n Y q} (h : T.Fits ord V ((Nat.le_succ q).trans hq))
    (hi : top hq ≠ 0) : T.PoleRegular (prev (top hq)) 0 (T.rim (top hq)) (T.eval ord V.root) := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact h.row.pole.restrict (T.rim_annulus _ _)
lemma Fits.extract (h : T.Fits ord (.step V S H) hq) (ho : ∀ t ∉ S.set, H t = 0)
    {d t : ℝ} (ht : t ≤ d) (he : ε ∈ Ioc (0:ℝ) 1) :
    Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
      (T.eval ord V - T.partialSum ord (top hq) (insert t (S.cut d)) H) d := by
  rw [← T.off_cut ho (Finset.subset_insert _ _) (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ht
    exact (Support.mem_cut.mp hu).2)]
  exact h.2.2 d ε he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Fits
section -- module Hilbert16.Transfer.Tree.First
noncomputable section
namespace Hilbert16.Transfer
open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}
namespace Tree
variable {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support} {O : Set Y}
lemma null_step : (step V S H).Null O ↔ ∀ t, (H t).Null O := by
  constructor
  · exact fun h t w y hy => h (t::w) y hy
  intro h w y hy
  cases w with
  | nil => intro σ; rfl
  | cons t w => exact h t w y hy
public def budget (S : Support) (s : ℝ) := insert s (S.cut (s+1))
public inductive Lead (O : Set Y) : {q : ℕ} → Tree n Y q → Exponent q → (Bool → Y → ℂ) → ℕ → Prop
  | pair (F : Bool → Y → ℂ) : Lead O (.pair F) 0 F 0
  | step {q : ℕ} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support} {s : ℝ}
      {v : Exponent q} {F : Bool → Y → ℂ} {d : ℕ} (earlier : ∀ t < s, (H t).Null O)
      (next : Lead O (H s) v F d) :
      Lead O (.step V S H) (Exponent.cons s v) F (3*(budget S s).card+1+d)
public inductive First (O : Set Y) : {q : ℕ} → Tree n Y q → Exponent q → (Y → ℂ) → ℕ → Prop
  | pair (F : Bool → Y → ℂ) (he : EqOn (F false) (F true) O) : First O (.pair F) 0 (F true) 0
  | step {q : ℕ} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support} {s : ℝ}
      {v : Exponent q} {F : Y → ℂ} {d : ℕ} (earlier : ∀ t < s, (H t).Null O)
      (next : First O (H s) v F d) :
      First O (.step V S H) (Exponent.cons s v) F (3*(budget S s).card+1+d)
variable {T : Tree n Y q} {v : Exponent q} {F : Bool → Y → ℂ} {d : ℕ}
theorem First.tip (f : Y → ℂ) : First O (tip (n := n) f) 0 f 0 := .pair (fun _ => f) (fun _ _ => rfl)
theorem Lead.diagonal (h : Lead O T v F d) (he : EqOn (F false) (F true) O) : First O T v (F true) d := by
  induction h with
  | pair => exact .pair _ he
  | step h _ ih => exact .step h (ih he)
lemma First.terminal {D : Tree n Y 0} {v : Exponent 0} {g : Y → ℂ} (h : First O D v g d) :
    (∀ x,x.2 ∈ O → D.root x = g x.2) ∧ d = 0 := by
  cases h with
  | pair F he =>
    refine ⟨fun x hx => ?_,rfl⟩
    change F (sign x) x.2 = F true x.2
    cases sign x
    · exact he hx
    rfl
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
theorem Legal.lead (h : Legal O T) (ht : ¬ T.Null O) : ∃ v F d, Lead O T v F d ∧
    (∀ σ,AnalyticOnNhd ℂ (F σ) O) ∧ ∃ y ∈ O, ∃ σ,F σ y ≠ 0 := by
  induction T with
  | pair F =>
    refine ⟨0,F,0,.pair F,h,?_⟩
    by_contra! hn
    refine ht fun w y hy σ => ?_
    cases w with
    | nil => exact hn _ hy σ
    | cons _ _ => rfl
  | step V S H ih =>
    let X := {s | ¬ (H s).Null O}
    have hx : X.Nonempty := by
      by_contra! hn
      exact ht (null_step.mpr fun t => by_contra fun hh => (show t ∉ X by simp [hn]) hh)
    have hs : X ⊆ S.set := by
      intro s hh
      by_contra hn
      exact hh (by rw [h.1 _ hn]; exact null_zero _)
    have hf := (S.finite.mono hs).isWF
    let t := hf.min hx
    have he : ∀ s < t, (H s).Null O := fun s h => by_contra fun hn => h.not_ge (hf.min_le hx hn)
    obtain ⟨v,F,d,hd,ha,hb⟩ := ih t (h.2 t) (hf.min_mem hx)
    exact ⟨_,F,_,.step he hd,ha,hb⟩
theorem Legal.first (h : Legal O T) (ht : ¬ T.Null O)
    (he : ∀ v F d, Lead O T v F d → (∀ σ,AnalyticOnNhd ℂ (F σ) O) → EqOn (F false) (F true) O) :
    ∃ v F d, First O T v F d ∧ AnalyticOnNhd ℂ F O ∧ ∃ y ∈ O, F y ≠ 0 := by
  obtain ⟨v,F,d,hv,hF,y,hy,σ,hσ⟩ := h.lead ht
  have hh := he _ _ _ hv hF
  refine ⟨v,F true,d,hv.diagonal hh,hF true,y,hy,?_⟩
  cases σ
  · rwa [← hh hy]
  exact hσ
end Tree
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Tree.First
section -- module Hilbert16.Transfer.Tree.Match
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ}
  {D : Tree n Y q} {t : ℝ}
public structure Match (ord : β × ℂ → Y) (R : β → TestPath.Bands (J → ℂ)) (w : List ℝ) (D : Tree n Y q) : Prop where
  valid : ∀ x u, (R x).admissible (w++u)
  rows : ∀ u, raw R (w++u) = T.eval ord (D.rows u)
  array : ∀ x u y, (R x).array (w++u) y = D.marked u y
lemma match_bands (D : Tree n Y q) (J : Set Y) (ord : β × ℂ → Y) :
    T.Match ord (T.bands ord J D) [] D := ⟨fun _ _ => trivial,fun _ => rfl,fun _ _ _ => rfl⟩
variable {T}
lemma Match.root (h : T.Match ord R w D) : raw R w = T.eval ord D.root := by
  simpa only [List.append_nil,Tree.rows] using h.rows []
lemma Match.next (h : T.Match ord R w (.step V S H)) (t : ℝ) : T.Match ord R (w++[t]) (H t) := by
  refine ⟨fun x u => ?_, fun u => ?_,fun x u y => ?_⟩
  · rw [List.append_assoc]; exact h.valid x (t::u)
  · rw [List.append_assoc]; exact h.rows (t::u)
  rw [List.append_assoc]; exact h.array x (t::u) y
lemma Match.child (h : T.Match ord R w (.step V S H)) (t) :
    Moving.child R w t = T.eval ord (H t).root := (h.next t).root
lemma Match.zero (h : T.Match ord R w D) (hz : D.Null J) : ZeroAt (m := m) R w :=
  Eventually.of_forall fun x u => funext fun y => (h.array x u y).trans (Tree.marked_eq_zero.mpr (hz _ _ y.2))
lemma Match.remainder (h : T.Match ord R w (.step V S H)) (i : Fin (n+1)) (I : Finset ℝ) :
    (T.collars i 0).remainder (raw R w) (Moving.child R w) I =
      T.eval ord V - T.partialSum ord i I H := by
  unfold Expansion.Collars.remainder
  simp only [h.root,h.child]
  rfl
lemma tiny : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 from one_pos)).filter_mono
    nhdsWithin_le_nhds] with ε h₁ h₂ using ⟨h₁,h₂.le⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Match.locate {b : ℕ} {h : q ≤ n+1} (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D h)
    (u : List ℝ) (hu : u.length+b=q) :
    ∃ (d : Tree n Y b) (hh : b ≤ n+1), T.Match ord R (w++u) d ∧ d.Legal J ∧ T.Fits ord d hh := by
  induction u generalizing q w with
  | nil =>
    simp only [List.length_nil,zero_add] at hu
    subst b
    rw [List.append_nil]
    exact ⟨D,h,hm,hl,hf⟩
  | cons t u ih =>
    cases D with
    | pair F => simp at hu
    | step V S H =>
      obtain ⟨d,hh,hm,hl,hf⟩ := ih (hm.next t) (hl.2 t) (hf.2.1 t) (by simp only [List.length_cons] at hu; omega)
      rw [List.append_assoc] at hm
      exact ⟨d,hh,hm,hl,hf⟩
variable [m.NeBot]
lemma Match.bounded {D : Tree n Y 0} (hm : T.Match ord R w D) (hl : D.Legal J) (hk : K ⊆ J)
    (ho : T.OnBand ord K 0) : ∀ᶠ ε in 𝓝[>] 0, ∃ C, ∀ᶠ x in T.points 0 (T.collar 0 ε),
      ‖raw R w x‖ ≤ Real.exp C := by
  cases D with
  | pair F =>
    have h (σ) : ContinuousOn (fun y => ‖F σ y‖) K := fun y hy => (hl σ y (hk hy)).continuousAt.norm.continuousWithinAt
    choose c hc using fun σ => (ho.compact.image_of_continuousOn (h σ)).bddAbove
    let C := max (c false) (c true)
    have hC (σ) (y : Y) (hy : y ∈ K) : ‖F σ y‖ ≤ C :=
      (hc σ (mem_image_of_mem _ hy)).trans (by cases σ <;> simp [C])
    rw [hm.root]
    filter_upwards [tiny] with ε he
    refine ⟨C,?_⟩
    filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
    exact (hC _ _ hx).trans (by linarith [Real.add_one_le_exp C])
lemma Match.terminal_zero {D : Tree n Y 0} (hm : T.Match ord R w D) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hz : ∀ y ∈ J, ∀ σ,D.sideArray σ [] y = 0) : ∀ᶠ ε in 𝓝[>] 0,
      (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar 0 ε)] raw R w := by
  cases D
  rw [hm.root]
  filter_upwards [tiny] with ε he
  filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
  exact (hz _ (hk hx) _).symm
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Match
section -- module Hilbert16.Transfer.Tree.Fixed
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ord : ℂ → Y}
  {S : Support} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
  {J K : Set Y} {R : Bands (J → ℂ)} {w : List ℝ}
public def treeBands (ord : ℂ → Y) (J : Set Y) (F : Tree n Y (n+1)) :=
  F.bands J (fun z => (fun i => D.Z i z,ord z))
lemma raw_budget (hm : D.moving.Match (fun x => ord x.2) (fun _ => R) w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : D.moving.Fits (fun x => ord x.2) (.step V S H) hq)
    (hk : K ⊆ J) (ho : D.moving.OnBand (fun x => ord x.2) K 0) (t : ℝ) :
    D.RawBudget R (top hq) w t (t+1) (Tree.budget S t) := by
  let T := D.moving
  let i := top hq
  let I := Tree.budget S t
  refine ⟨Finset.mem_insert_self _ _,lt_add_one _,?_,fun s _ => ?_⟩
  · filter_upwards [Moving.tiny] with ε he
    have hs := hf.extract hl.1 (lt_add_one t).le he
    rw [← hm.remainder] at hs
    obtain ⟨C,hC⟩ := hs
    obtain ⟨u,hu⟩ := (T.fixed hC).exists
    refine ⟨C,?_⟩
    filter_upwards [hu] with z hz
    simp only [Expansion.Collars.remainder,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply] at hz ⊢
    exact hz
  refine ⟨fun hi => ?_,fun hi => ?_,fun hi hz => ?_⟩
  · have ht := Moving.Fits.rim (hf.2.1 s) hi
    rw [← hm.child] at ht
    exact ⟨hm.valid 0 [s],D.outer_poles hi ht.growth,.of_forall fun _ _ he hg hs => patch_poles hi he hg ht hs⟩
  · have hu : q = 0 := congrArg Fin.val hi
    subst q
    filter_upwards [(hm.next s).bounded (hl.2 s) hk ho] with ε he
    obtain ⟨C,hC⟩ := he
    obtain ⟨u,hu⟩ := (T.fixed hC).exists
    exact ⟨C,hu⟩
  have hu : q = 0 := congrArg Fin.val hi
  subst q
  have ht : ∀ y ∈ J, ∀ σ,(H s).sideArray σ [] y = 0 := by
    intro y hy
    have he := hm.array 0 [s] ⟨y,hy⟩
    rw [hz] at he
    exact Tree.marked_eq_zero.mp he.symm
  filter_upwards [(hm.next s).terminal_zero hk ho ht] with ε he
  obtain ⟨u,hu⟩ := (T.fixed he).exists
  exact hu
theorem tree_expands {F : Tree n Y (n+1)} (hl : F.Legal J)
    (hf : D.moving.Fits (fun x => ord x.2) F le_rfl) (hk : K ⊆ J)
    (ho : D.moving.OnBand (fun x => ord x.2) K 0) : D.Expands (D.treeBands ord J F) := by
  have hm := D.moving.match_bands F J (fun x => ord x.2)
  intro i w hw _ _ t _
  obtain ⟨Q,hq,hm,hl,hf⟩ := hm.locate hl hf w (b := i.val+1) (by omega)
  cases Q with
  | step V S H =>
    refine ⟨t,t+1,Tree.budget S t,le_rfl,?_⟩
    exact D.raw_budget hm hl hf hk ho t
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem tree_regular {F : Tree n Y (n+1)} (hf : D.moving.Fits (fun x => ord x.2) F le_rfl) :
    D.Regular (Fin.last n) (D.zone (Fin.last n)) ((D.treeBands ord J F).band []) := by
  obtain ⟨u,hu⟩ := hf.regular.fixed.exists
  simp only [treeBands,Tree.bands,Tree.rows]
  exact hu
end Hilbert16.Flags.Layout.TestPath
end
end -- module Hilbert16.Transfer.Tree.Fixed
section -- module Hilbert16.Transfer.Tree.Generated
noncomputable section
namespace Hilbert16.Transfer
open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}
open Generated Layout
open scoped Classical
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P I : Type} [Fintype P] [Fintype I]
  {J : Set Y} {H : P → Space Y I ℂ → ℂ}
namespace Tree
public def generatedFn (h : q ≤ n+1) (a : Generators q P I) (H : P → Space Y I ℂ → ℂ)
    (x : Point n Y) : ℂ :=
  a.read (character (fun j (x : Point n Y) => x.1 (down h j))) H x.2 x
public def generated : {q : ℕ} → {P I : Type} → [Fintype P] → [Fintype I] → (q ≤ n+1) →
    Generators q P I → (P → Space Y I ℂ → ℂ) → Tree n Y q
  | 0, _, _, _, _, _, _, H => .tip (fun y => ∑ u, H u (y,0))
  | _+1, _, _, _, _, h, a, H =>
    .step (generatedFn h a H) ⟨range a.level,a.parents⟩ fun t =>
      if t ∈ range a.level then generated ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) else 0
lemma generated_legal (h : q ≤ n+1) (a : Generators q P I) (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    Legal J (generated h a H) := by
  induction q generalizing P I with
  | zero =>
    exact fun _ y hy => Finset.analyticAt_fun_sum _ (fun u _ =>
      (ha _ hy u).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  | succ q ih =>
    rw [generated,Legal]
    refine ⟨fun _ ht => if_neg ht,fun t => ?_⟩
    split
    · exact ih _ _ (fun _ hy => a.fn_analytic (ha _ hy) t)
    exact legal_zero J
end Tree
end Hilbert16.Transfer
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer Generated
open scoped Classical
variable {q : ℕ} {Y I P' : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype P'] [Fintype I]
  {J : Set Y} {ord : β × ℂ → Y} {H : P' → Space Y I ℂ → ℂ}
lemma generated_eval (h : q ≤ n+1) (a : Generators q P' I) :
    T.eval ord (Tree.generated h a H).root = T.read h a H ord := by
  cases q with
  | zero =>
    have he : IsEmpty I := ⟨fun i => by
      have ht := a.pos i
      rw [Subsingleton.elim (a.step i) 0] at ht
      exact lt_irrefl _ ht⟩
    funext x
    change (∑ u, H u (ord x,0)) = ∑ u, character (T.stack h) (.ofAdd (a.shift u)) x *
      H u (ord x,a.inputs (character (T.stack h)) x)
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Subsingleton.elim (a.shift u) 0,Subsingleton.elim (a.inputs _ x) 0]
    simp
  | succ q => rfl
theorem fits_generated (T : L.Moving m A B U p) [m.NeBot] (h : q ≤ n+1) (a : Generators q P' I)
    (hA : 0 < A) (hb : ∀ j, Buffers A (extend h (a.step j)))
    (ho : T.OnBand ord J 0) (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.Fits ord (Tree.generated h a H) h := by
  induction q generalizing P' I with
  | zero => trivial
  | succ q ih =>
    have ht := ho.higher (Fin.zero_le (top h))
    rw [Tree.generated,Fits,FitsOn]
    refine ⟨(T.regular_read a h hA hb ht ha).row,fun t => ?_,fun d ε he => ?_⟩
    · split
      · refine ih _ _ ?_ (fun _ hy => a.fn_analytic (ha _ hy) t)
        intro j
        change Buffers A (extend _ (Exponent.tail (a.step j.val)))
        rw [extend_tail h j.2]
        exact hb j.val
      exact T.fits_zero _ _
    have hz := T.extraction_read a h ht ha he d
    have hh : T.partialSum ord (top h) (a.cut d) (fun t =>
        if t ∈ range a.level then Tree.generated ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) else 0) =
        ∑ t ∈ a.cut d, Expansion.weight (T.Z (top h)) (-t) *
          T.read ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) ord := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [if_pos (a.mem_cut.mp ht).1,T.generated_eval]
    rw [← hh] at hz
    exact hz
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Generated
section -- module Hilbert16.Transfer.Tree.Leaf
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ}
  {D : Tree n Y q} {t : ℝ}
variable {T} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Match.budget (hm : T.Match ord R w (.step V S H)) (hl : Tree.Legal J (.step V S H))
    (hf : T.Fits ord (.step V S H) hq) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hz : ∀ s < t, (H s).Null J) : T.Budget R (top hq) w t (Tree.budget S t) := by
  refine ⟨Finset.mem_insert_self _ _,⟨t+1,lt_add_one _,?_⟩,?_,?_,?_,?_⟩
  · filter_upwards [tiny] with ε he
    rw [hm.remainder]
    exact hf.extract hl.1 (lt_add_one _).le he
  · intro hi s _
    rw [hm.child]
    have hh := Moving.Fits.rim (hf.2.1 s) hi
    exact ⟨Eventually.of_forall fun x => hm.valid x [s],
      fun k => (hh.growth.restrict (T.later (Nat.zero_le k))).rim hi,
      .of_forall fun _ _ _ he hg hs => T.patch_poles hi he hg (hh.restrict (T.later (Nat.zero_le _))) hs⟩
  · exact fun _ s _ ht => (hm.next s).zero (hz _ ht)
  · intro hi s _
    have h : q = 0 := congrArg Fin.val hi
    subst q
    exact (hm.next s).bounded (hl.2 s) hk ho
  intro hi s _ ht
  have h : q = 0 := congrArg Fin.val hi
  subst q
  exact (hm.next s).terminal_zero hk ho (hz _ ht [])
theorem Match.leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y))
    (hg : ContinuousAt g y) (hv : Tree.First J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ (g y) (g y) (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := hv.terminal
      have hs : μ 0 = s := hμ 0
      have hb := hm.budget hl hf hk ho hz
      have hu : ∀ σ, T.Lateral (Moving.child R w s) σ (g y) := by
        intro σ
        rw [hm.child]
        filter_upwards [tiny] with ε hε
        have hl : T.half 0 (T.collar 0 ε) 0 σ ≤ T.points 0 (T.zone 0) := inf_le_left.trans (T.collar_zone 0 0 hε)
        refine ((hg.tendsto.comp ht).mono_left hl).congr' ?_
        exact (ho.mem.filter_mono hl).mono fun x hx => (he (T.point ord x) (hk hx)).symm
      subst s
      exact .terminal _ _ hb (hu _) (hu _)
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have ha := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu
      have hb := hm.budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha
theorem Fits.leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.Fits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ContinuousAt g y)
    (hv : Tree.First J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) (g y) (g y) (Fin.last n) [] d := by
  refine (T.match_bands D J ord).leaf hl hf hk ho ht hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Leaf
section -- module Hilbert16.Transfer.Tree.Universal
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
lemma moving_far {O : Set ℂ} {P : ℂ → Prop} (hp : ∀ᶠ z in far O, P z) :
    ∀ᶠ x in D.moving.points 0 (fun _ => O), P x.2 := by
  obtain ⟨u,h⟩ := eventually_far.mp hp
  refine D.moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop u] with v hv z hz hu
  exact h _ hz (hv.trans ((le_max_right _ _).trans ((D.moving.stage_start 0 _).trans hu)))
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
variable {ord : β × ℂ → Y}
public structure Inputs (bg : Fin (n+1) → Y → ℂ) (J K : Set Y) (ord : β × ℂ → Y) : Prop where
  subset : K ⊆ J
  band : T.OnBand ord K 0
  background : ∀ᶠ x in T.points 0 (T.zone 0), ∀ j, L.dep j → bg j (ord x) = T.b x.1 j x.2
  control : ∃ M : ℝ, ∀ᶠ x in m, L.Holo B M (T.b x)
lemma Inputs.fixed {T : L.Moving m A B U p drift} (h : T.Inputs bg J K ord) :
    ∀ᶠ x in m, (T.D x).moving.Inputs bg J K (fun u => ord (x,u.2)) := by
  obtain ⟨M,hM⟩ := h.control
  filter_upwards [T.fixed h.band.mem,T.fixed h.band.hol,T.fixed h.background,hM] with x ho hv hb hM
  let D := T.D x
  exact ⟨h.subset,⟨h.band.compact,D.moving_far ho,D.moving_far hv⟩,D.moving_far hb,
    M,Eventually.of_forall fun _ => hM⟩
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Flags.Layout
open Set Filter Topology Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  {A B U p : ℝ} {h : q ≤ n+1}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
public def FitsAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.Fits ord D h
public structure Certified (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop where
  legal : D.Legal J
  fits : ∀ᶠ A in atTop, L.FitsAll A bg J D h
theorem certified_generated {I P : Type} [Fintype P] [Fintype I] (a : Generated.Generators q P I)
    {F : P → Generated.Space Y I ℂ → ℂ} (hf : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (F u) (y,0)) :
    L.Certified bg J (Tree.generated h a F) h := by
  refine ⟨Tree.generated_legal h a hf,?_⟩
  have hb := eventually_all.mpr fun j => eventually_buffers (extend h (a.step j))
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with A hb hA
  intro β m _ B U p T ord K hK
  exact T.fits_generated h a hA hb hK.band (fun _ hy => hf _ (hK.subset hy))
variable {L} {β : Type} {m : Filter β} {T : L.Moving m A B U p}
  {D : Tree n Y (n+1)} {ord : β × ℂ → Y}
theorem FitsAll.expands (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) : T.Expands (T.bands ord J D) := by
  filter_upwards [hi.fixed] with x hx
  exact (T.D x).tree_expands hl (hf _ hx) hi.subset hx.band
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Tree.Universal
section -- module Hilbert16.Transfer.Tree.Sum
noncomputable section
namespace Hilbert16.Transfer
open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}
namespace Support
variable {I : Type} (s : Finset I) (S : I → Support)
public def unions : Support where
  set := ⋃ i ∈ s, (S i).set
  finite d := by
    simp only [iUnion_inter]
    exact s.finite_toSet.biUnion fun _ _ => (S _).finite d
@[simp] lemma mem_unions (t : ℝ) : t ∈ (unions s S).set ↔ ∃ i ∈ s, t ∈ (S i).set := by
  simp [unions]
lemma cut_subset {i : I} (hi : i ∈ s) (d) : (S i).cut d ⊆ (unions s S).cut d := by
  intro t ht
  obtain ⟨ht,hd⟩ := mem_cut.mp ht
  exact mem_cut.mpr ⟨(mem_unions _ _ _).mpr ⟨i,hi,ht⟩,hd⟩
end Support
namespace Tree
public def values : Tree n Y 0 → Bool → Y → ℂ
  | .pair f => f
public def value (D : Tree n Y 0) := D.values true
public def support : Tree n Y (q+1) → Support
  | .step _ I _ => I
public def next : Tree n Y (q+1) → ℝ → Tree n Y q
  | .step _ _ H => H
lemma pair_values (D : Tree n Y 0) : pair D.values = D := by cases D; rfl
lemma step_eta (D : Tree n Y (q+1)) : step D.root D.support D.next = D := by cases D; rfl
variable {I : Type} (s : Finset I)
public def sum : {q : ℕ} → (I → Tree n Y q) → Tree n Y q
  | 0, F => .pair (fun σ => ∑ i ∈ s,(F i).values σ)
  | _+1,F => .step (∑ i ∈ s,(F i).root) (Support.unions s fun i => (F i).support)
    (fun t => sum (fun i => (F i).next t))
lemma sum_root (F : I → Tree n Y q) : (sum s F).root = ∑ i ∈ s,(F i).root := by
  cases q with
  | zero =>
    funext x
    simp only [sum,root,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases F i; rfl
  | succ q => rfl
lemma sum_zero {F : I → Tree n Y q} (h : ∀ i ∈ s, F i = 0) : sum s F = 0 := by
  induction q with
  | zero =>
    unfold sum
    congr 1
    funext σ
    exact Finset.sum_eq_zero (fun i hi => by rw [h i hi]; rfl)
  | succ q ih =>
    rw [sum,zero_step]
    congr 1
    · exact Finset.sum_eq_zero fun i hi => by rw [h i hi,zero_root]
    · apply Support.ext; intro t
      rw [Support.mem_unions,Support.zero_set]
      simp only [mem_empty_iff_false,iff_false]
      rintro ⟨i,hi,he⟩
      rw [h _ hi] at he
      exact he
    exact funext fun t => ih (fun i hi => by rw [h i hi]; rfl)
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {D : Tree n Y (q+1)}
lemma Legal.unroll (h : D.Legal J) : (∀ t ∉ D.support.set, D.next t = 0) ∧ ∀ t, (D.next t).Legal J := by
  cases D; exact h
lemma legal_sum {F : I → Tree n Y q} (h : ∀ i ∈ s, (F i).Legal J) : (sum s F).Legal J := by
  induction q with
  | zero =>
    refine fun σ y hy => Finset.analyticAt_sum _ fun i hi => ?_
    have ht := h i hi
    rw [← (F i).pair_values] at ht
    exact ht σ _ hy
  | succ q ih =>
    refine ⟨fun t ht => sum_zero _ (fun i hi => (h i hi).unroll.1 t ?_),fun t => ih fun i hi => (h i hi).unroll.2 t⟩
    exact fun he => ht ((Support.mem_unions _ _ _).mpr ⟨i,hi,he⟩)
end Tree
end Hilbert16.Transfer
end
end -- module Hilbert16.Transfer.Tree.Sum
section -- module Hilbert16.Transfer.Tree.Collect
noncomputable section
namespace Hilbert16.Transfer
open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}
namespace Tree
variable {I : Type} (F : I → Tree n Y (q+1))
public structure Local : Prop where
  finite : ∀ d : ℝ, {i | ∃ t ∈ (F i).support.set, t ≤ d}.Finite
namespace Local
variable {F} (h : Local F)
public def index (d : ℝ) := (h.finite d).toFinset
@[simp] lemma mem_index (d : ℝ) (i : I) : i ∈ h.index d ↔ ∃ t ∈ (F i).support.set, t ≤ d :=
  Set.Finite.mem_toFinset _
lemma mono_index {t d : ℝ} (hd : t ≤ d) : h.index t ⊆ h.index d := by
  intro i hi
  obtain ⟨u,hu,ht⟩ := (h.mem_index _ _).mp hi
  exact (h.mem_index _ _).mpr ⟨u,hu,ht.trans hd⟩
public def parents : Support where
  set := ⋃ i, (F i).support.set
  finite d := by
    refine ((Support.unions (h.index d) (fun i => (F i).support)).finite d).subset ?_
    rintro t ⟨ht,hd⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨(Support.mem_unions _ _ _).mpr ⟨i,(h.mem_index _ _).mpr ⟨t,hi,hd⟩,hi⟩,hd⟩
lemma cut_subset (i : I) (d : ℝ) : (F i).support.cut d ⊆ h.parents.cut d := by
  intro t ht
  obtain ⟨hi,hd⟩ := Support.mem_cut.mp ht
  exact Support.mem_cut.mpr ⟨mem_iUnion_of_mem i hi,hd⟩
public def children (t : ℝ) := sum (h.index t) fun i => (F i).next t
public def collect (V : Point n Y → ℂ) : Tree n Y (q+1) := .step V h.parents h.children
lemma children_root (t : ℝ) (s : Finset I) (hs : h.index t ⊆ s)
    (ho : ∀ i, t ∉ (F i).support.set → (F i).next t = 0) :
    (h.children t).root = ∑ i ∈ s, ((F i).next t).root := by
  rw [children,sum_root]
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [ho _ (fun hu => hi ((h.mem_index _ _).mpr ⟨_,hu,le_rfl⟩)),zero_root]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
lemma legal_collect {V : Point n Y → ℂ} (hl : ∀ i, (F i).Legal J) : (h.collect V).Legal J := by
  refine ⟨fun t ht => sum_zero _ fun i _ => ?_,fun t => legal_sum _ fun i _ => (hl i).unroll.2 t⟩
  exact (hl i).unroll.1 t (fun hu => ht (mem_iUnion_of_mem i hu))
end Local
end Tree
end Hilbert16.Transfer
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {I : Type} (s : Finset I)
lemma eval_sum (D : I → Point n Y → ℂ) :
    T.eval ord (∑ i ∈ s, D i) = ∑ i ∈ s,T.eval ord (D i) := by
  funext x; simp [eval]
lemma partialSum_collect {D : I → Tree n Y (q+1)} {d : ℝ}
    (hS : ∀ u ∈ s, (D u).support.cut d ⊆ S.cut d)
    (ho : ∀ u ∈ s, ∀ t ∉ (D u).support.set, (D u).next t = 0)
    (hr : ∀ t ∈ S.cut d, (H t).root = ∑ u ∈ s, ((D u).next t).root) :
    T.partialSum ord i (S.cut d) H = ∑ u ∈ s, T.partialSum ord i ((D u).support.cut d) (D u).next := by
  have he : T.partialSum ord i (S.cut d) H = ∑ t ∈ S.cut d, ∑ u ∈ s,
      Expansion.weight (T.Z i) (-t) * T.eval ord ((D u).next t).root := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hr _ ht,T.eval_sum,Finset.mul_sum]
  rw [he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  exact (T.off_cut (ho _ hu) (hS _ hu) (fun _ ht => (Support.mem_cut.mp ht).2)).symm
lemma Fits.unroll {T : L.Moving m A B U p drift} {D : Tree n Y (q+1)} (h : T.Fits ord D hq) :
    T.Fits ord (.step D.root D.support D.next) hq := by rw [D.step_eta]; exact h
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
theorem fits_sum {D : I → Tree n Y q} {h : q ≤ n+1}
    (hl : ∀ i ∈ s, (D i).Legal J) (hf : ∀ i ∈ s, T.Fits ord (D i) h) : T.Fits ord (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [Tree.sum,Fits,FitsOn,T.eval_sum]
    refine ⟨RowRegular.sum (fun i hi => (hf i hi).row),
      fun t => ih (fun i hi => (hl i hi).unroll.2 t) (fun i hi => (hf i hi).unroll.2.1 t),fun d ε he => ?_⟩
    rw [T.partialSum_collect s (D := D) (S := Support.unions s fun i => (D i).support)
      (H := fun t => Tree.sum s fun i => (D i).next t) (fun i hi => Support.cut_subset s (fun i => (D i).support) hi d)
      (fun i hi => (hl i hi).unroll.1) (fun _ _ => Tree.sum_root _ _),← Finset.sum_sub_distrib]
    exact Expansion.Estimate.sum fun i hi => (hf i hi).unroll.2.2 d ε he
theorem fits_collect_row {D : I → Tree n Y (q+1)} (hc : Tree.Local D)
    (hl : ∀ i, (D i).Legal J) (hf : ∀ i, T.Fits ord (D i) hq)
    (hr : T.RowRegular (top hq) (T.eval ord V))
    (he : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (D u).root) d) :
    T.Fits ord (hc.collect V) hq := by
  refine ⟨hr,fun t => T.fits_sum _ (fun i _ => (hl i).unroll.2 t)
    (fun i _ => (hf i).unroll.2.1 t),fun d ε hh => ?_⟩
  obtain ⟨s,hs,hb⟩ := he d ε hh
  rw [T.partialSum_collect s (D := D) (fun i _ => hc.cut_subset i d)
    (fun i _ => (hl i).unroll.1) (fun t ht => hc.children_root t s
      ((hc.mono_index (Support.mem_cut.mp ht).2).trans hs) (fun i => (hl i).unroll.1 t))]
  have ht := Expansion.Estimate.sum (s := s) (fun i _ => (hf i).unroll.2.2 d ε hh)
  rw [Finset.sum_sub_distrib] at ht
  simpa only [sub_add_sub_cancel] using hb.add ht
theorem fits_collect {D : I → Tree n Y (q+1)} (hc : Tree.Local D)
    (hl : ∀ i, (D i).Legal J) (hf : ∀ i, T.Fits ord (D i) hq)
    (hr : T.Regular (top hq) 0 (T.zone (top hq)) (T.eval ord V))
    (he : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (D u).root) d) :
    T.Fits ord (hc.collect V) hq := by
  exact T.fits_collect_row hc hl hf hr.row he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Collect
section -- module Hilbert16.Transfer.Tree.Index
noncomputable section
namespace Hilbert16.Transfer
open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}
public structure Index (I : Type) where
  rate : I → ℝ
  injective : Function.Injective rate
  finite : ∀ d, {i | rate i ≤ d}.Finite
namespace Index
open scoped Classical
variable {I : Type} (a : Index I) (F : I → Tree n Y q)
public def cut (d : ℝ) := (a.finite d).toFinset
@[simp] lemma mem_cut (d i) : i ∈ a.cut d ↔ a.rate i ≤ d := Set.Finite.mem_toFinset _
public def support : Support where
  set := range a.rate
  finite d := ((a.finite d).image a.rate).subset (by
    rintro _ ⟨⟨i,rfl⟩,h⟩; exact ⟨_,h,rfl⟩)
lemma support_cut (d) : a.support.cut d = (a.cut d).image a.rate := by
  ext u
  simp only [Support.mem_cut,support,mem_range,Finset.mem_image,mem_cut]
  aesop
public def next (t : ℝ) := if h : t ∈ range a.rate then F h.choose else 0
@[simp] lemma next_rate (u : I) : a.next F (a.rate u) = F u := by
  have hu := mem_range_self (f := a.rate) u
  rw [next,dif_pos hu,a.injective hu.choose_spec]
public def node (V : Point n Y → ℂ) : Tree n Y (q+1) := .step V a.support (a.next F)
lemma node_legal [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {V : Point n Y → ℂ}
    (h : ∀ i, (F i).Legal J) : (a.node F V).Legal J := by
  refine ⟨fun _ ht => dif_neg ht,fun t => ?_⟩
  unfold next
  split
  · exact h _
  exact Tree.legal_zero _
public def single (s : ℝ) : Index Unit :=
  ⟨fun _ => s,fun _ _ _ => Subsingleton.elim _ _,fun _ => Set.toFinite _⟩
public def actions {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) : Index ℕ where
  rate := Layout.Moving.frequency γ ρ
  injective := (Layout.Moving.frequency_strict hγ hρ).injective
  finite d := by
    have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const hγ).atTop_mul_const hρ
    obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually_gt_atTop d)
    exact (finite_Iio M).subset fun j hj => lt_of_not_ge fun h => (hM _ h).not_ge hj
end Index
end Hilbert16.Transfer
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {I : Type} (a : Transfer.Index I) (D : I → Tree n Y q)
lemma partialSum_index (d : ℝ) : T.partialSum ord i (a.support.cut d) (a.next D) =
    ∑ u ∈ a.cut d, Expansion.weight (T.Z i) (-(a.rate u)) * T.eval ord (D u).root := by
  unfold partialSum
  rw [a.support_cut,Finset.sum_image a.injective.injOn]
  simp only [Index.next_rate]
variable [m.NeBot]
lemma lower_subexp (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1)
    (hg : T.Growth j 0 (T.zone j) G) : Expansion.Subexponential (T.points 0 (T.collar i ε)) (T.re i) G := by
  obtain ⟨C,hC,K,_,hg⟩ := hg
  intro c hc
  have hw : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  let δ := c/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ c := by unfold δ; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht := (T.core_order hj hw hd 0).filter_mono (T.collar_core i 0 he)
  have hs := T.collar_zone i 0 he
  refine ⟨K,?_⟩
  filter_upwards [hg.filter_mono (hs.trans (T.zone_le hj.le 0)),ht,
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono hs] with x hg ht hv
  refine hg.trans (Real.exp_le_exp.mpr ?_)
  unfold re at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_right hδ hv]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
lemma child_subexp {D : Tree n Y q} (hf : T.Fits ord D ((Nat.le_succ q).trans hq)) (hl : D.Legal J)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    Expansion.Subexponential (T.points 0 (T.collar (top hq) ε)) (T.re (top hq)) (T.eval ord D.root) := by
  cases q with
  | zero =>
    cases D with
    | pair F =>
      have hc (σ) : ContinuousOn (fun y => ‖F σ y‖) K := fun y hy => (hl σ _ (hk hy)).continuousAt.norm.continuousWithinAt
      choose b hb using fun σ => (ho.compact.image_of_continuousOn (hc σ)).bddAbove
      have hC (σ) (y : Y) (hy : y ∈ K) : ‖F σ y‖ ≤ max (b false) (b true) :=
        (hb σ (mem_image_of_mem _ hy)).trans (by cases σ <;> simp)
      have hs := T.collar_zone 0 0 he
      exact .bounded ((ho.mem.filter_mono hs).mono fun _ hx => hC _ _ hx)
        (((T.re_large 0 0).eventually_ge_atTop 0).filter_mono hs)
  | succ q => exact hf.row.pole.growth.lower (Nat.lt_succ_self q) he (T.child_annulus _ _ he)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Index
section -- module Hilbert16.Transfer.Tree.Assemble
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {I : Type} (a : Transfer.Index I) (D : I → Tree n Y q)
  [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
theorem fits_index_row (ho : T.OnBand ord K 0) (hk : K ⊆ J) (hl : ∀ u, (D u).Legal J)
    (hf : ∀ u, T.Fits ord (D u) ((Nat.le_succ _).trans hq))
    (hr : T.RowRegular (top hq) (T.eval ord V))
    (ha : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, a.cut d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s, Expansion.weight (T.Z (top hq)) (-(a.rate u)) * T.eval ord (D u).root) d) :
    T.Fits ord (a.node D V) hq := by
  classical
  refine ⟨hr,fun t => ?_,fun d ε he => ?_⟩
  · unfold Transfer.Index.next
    split
    · exact hf _
    exact T.fits_zero _ _
  let i := top hq
  let Q := fun u => Expansion.weight (T.Z i) (-(a.rate u)) * T.eval ord (D u).root
  let l' := T.points 0 (T.collar i ε)
  obtain ⟨s,hs,hg⟩ := ha d ε he
  have ht : Expansion.Estimate l' (T.re i) (∑ u ∈ s \ a.cut d, Q u) d := by
    refine Expansion.Estimate.sum fun u hu => ?_
    have hd := lt_of_not_ge fun hd => (Finset.mem_sdiff.mp hu).2 ((a.mem_cut _ _).mpr hd)
    have h := T.child_subexp (hq := hq) (hf u) (hl u) hk ho he
    have hh : Expansion.Estimate l' (T.re i) (Expansion.weight (T.Z i) (-(a.rate u))) (a.rate u) :=
      Expansion.weight_bound (Eventually.of_forall fun _ => le_rfl)
    rw [show Q u = T.eval ord (D u).root * Expansion.weight (T.Z i) (-(a.rate u)) from mul_comm _ _]
    exact hh.mul_subexponential h hd
  have hh := hg.add ht
  rw [T.partialSum_index]
  change Expansion.Estimate l' _ (T.eval ord V - ∑ u ∈ a.cut d, Q u) d
  change Expansion.Estimate l' _ (T.eval ord V - ∑ u ∈ s, Q u + ∑ u ∈ s \ a.cut d, Q u) d at hh
  rwa [← Finset.sum_sdiff hs,add_comm (∑ u ∈ s \ a.cut d, Q u),sub_add_eq_sub_sub,sub_add_cancel] at hh
theorem fits_index (ho : T.OnBand ord K 0) (hk : K ⊆ J) (hl : ∀ u, (D u).Legal J)
    (hf : ∀ u, T.Fits ord (D u) ((Nat.le_succ _).trans hq))
    (hr : T.Regular (top hq) 0 (T.zone (top hq)) (T.eval ord V))
    (ha : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, a.cut d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s, Expansion.weight (T.Z (top hq)) (-(a.rate u)) * T.eval ord (D u).root) d) :
    T.Fits ord (a.node D V) hq := by
  exact T.fits_index_row a D ho hk hl hf hr.row ha
theorem fits_single_row (ho : T.OnBand ord K 0) (hk : K ⊆ J) {D : Tree n Y q} (hl : D.Legal J)
    (hf : T.Fits ord D ((Nat.le_succ _).trans hq))
    (hr : T.RowRegular (top hq) (T.eval ord V)) (t : ℝ)
    (he : T.eval ord V = Expansion.weight (T.Z (top hq)) (-t) * T.eval ord D.root) :
    T.Fits ord ((Index.single t).node (fun _ => D) V) hq := by
  refine T.fits_index_row _ _ ho hk (fun _ => hl) (fun _ => hf) hr fun _ _ _ => ?_
  refine ⟨Finset.univ,Finset.subset_univ _,0,?_⟩
  simp [Index.single,he,Real.exp_nonneg]
theorem fits_single (ho : T.OnBand ord K 0) (hk : K ⊆ J) {D : Tree n Y q} (hl : D.Legal J)
    (hf : T.Fits ord D ((Nat.le_succ _).trans hq))
    (hr : T.Regular (top hq) 0 (T.zone (top hq)) (T.eval ord V)) (t : ℝ)
    (he : T.eval ord V = Expansion.weight (T.Z (top hq)) (-t) * T.eval ord D.root) :
    T.Fits ord ((Index.single t).node (fun _ => D) V) hq := by
  exact T.fits_single_row ho hk hl hf hr.row t he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Assemble
section -- module Hilbert16.Transfer.Tree.Holo
noncomputable section
namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology Gluing
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}
lemma ray_zone (i : Fin (n+1)) {u : ℝ} (hu : -B ≤ u) : (u:ℂ) ∈ D.zone i := by
  have hs := D.ray_sector i hu
  exact D.zone_of hs ((div_nonneg (D.nonneg hs) two_pos.le).trans
    ((D.strip i _ hs).lower p D.exponent (D.ray_margin i hu)))
end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout
open Set Filter Topology Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {A B U p : ℝ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
public def HoloAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (V : Point n Y → ℂ) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord V)) x.2
variable {L} {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p}
  {D : Tree n Y (n+1)} {ord : β × ℂ → Y}
theorem FitsAll.zero_roots (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (hh : L.HoloAll A bg J D.root) (hn : D.Null J) (v : β → ℝ)
    (hv : ∀ᶠ x in m, T.eval ord D.root (x,0) = v x) (hs : ∀ᶠ x in m, T.stage 0 x ≤ 0) :
    ∀ᶠ x in m, (T.D x).ZeroRoot (T.bands ord J D x) (v x) := by
  let R := T.bands ord J D
  have he := (T.match_bands D J ord).root
  have hr := (hf T hi).regular
  have ha := hh T hi
  rw [← he] at hr ha hv
  filter_upwards [hf.expands hl hi,hr.fixed,T.fixed ha,T.every.mp ha,hv,hs] with x he hr ha ha' hv hs
  refine ⟨he,trivial,Tree.null_bands hn _,ha,hr.growth,fun u hu => ?_,hv⟩
  have ht := hs.trans hu
  have h := ha' (u:ℂ) ((T.D x).ray_zone _ ((T.back 0 _).le.trans ht)) ht
  exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt u)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Tree.Holo
section -- module Hilbert16.Flags.RawProduct
noncomputable section
open Function Filter Set Topology
open scoped Pointwise
namespace Hilbert16.Transfer
open Flags
namespace Support
variable (S T : Support)
public def plus : Support := ⟨S.set + T.set,S.finite.add T.finite⟩
public def pairs (a : ℝ) := Finset.antidiagonal S.finite.isWF.isPWO T.finite.isWF.isPWO a
@[simp] theorem mem_pairs {a : ℝ} {p : ℝ × ℝ} :
    p ∈ S.pairs T a ↔ p.1 ∈ S.set ∧ p.2 ∈ T.set ∧ p.1+p.2 = a :=
  Finset.mem_antidiagonal
theorem pairs_empty {a : ℝ} (ha : a ∉ (S.plus T).set) : S.pairs T a = ∅ := by
  ext p
  simp only [mem_pairs,Finset.notMem_empty,iff_false]
  exact fun h => ha ⟨p.1,h.1,p.2,h.2.1,h.2.2⟩
public def below (d : ℝ) := ((S.plus T).cut d).biUnion (S.pairs T)
theorem disjoint (d : ℝ) : (↑((S.plus T).cut d) : Set ℝ).PairwiseDisjoint (S.pairs T) := by
  intro a _ b _ h
  exact Finset.disjoint_left.mpr fun p hp hq => h
    (((S.mem_pairs T).mp hp).2.2.symm.trans ((S.mem_pairs T).mp hq).2.2)
@[simp] theorem mem_below {d : ℝ} {p : ℝ × ℝ} :
    p ∈ S.below T d ↔ p.1 ∈ S.set ∧ p.2 ∈ T.set ∧ p.1+p.2 ≤ d := by
  simp only [below,Finset.mem_biUnion,mem_cut,mem_pairs]
  constructor
  · rintro ⟨a,⟨_,ha⟩,hp,hq,rfl⟩
    exact ⟨hp,hq,ha⟩
  rintro ⟨hp,hq,ha⟩
  exact ⟨_,⟨⟨_,hp,_,hq,rfl⟩,ha⟩,hp,hq,rfl⟩
theorem below_subset {a d r : ℝ} (hs : a ∈ lowerBounds S.set) (ht : a ∈ lowerBounds T.set)
    (hr : d ≤ a+r) : S.below T d ⊆ S.cut r ×ˢ T.cut r := by
  intro p hp
  obtain ⟨hx,hy,hh⟩ := (S.mem_below T).mp hp
  exact Finset.mem_product.mpr ⟨mem_cut.mpr ⟨hx,by linarith [ht hy]⟩,mem_cut.mpr ⟨hy,by linarith [hs hx]⟩⟩
end Support
namespace Tree
variable {n q : ℕ} {Y : Type}
public def product : {q : ℕ} → Tree n Y q → Tree n Y q → Tree n Y q
  | 0,U,V => .pair (U.values * V.values)
  | _+1,U,V => .step (U.root * V.root) (U.support.plus V.support)
    (fun t => sum (U.support.pairs V.support t) fun p => product (U.next p.1) (V.next p.2))
@[simp] theorem product_root (U V : Tree n Y q) : (product U V).root = U.root * V.root := by
  cases q with
  | zero => cases U; cases V; rfl
  | succ q => rfl
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
theorem Legal.product {U V : Tree n Y q} (hU : U.Legal J) (hV : V.Legal J) :
    (Tree.product U V).Legal J := by
  induction q with
  | zero => cases U; cases V; exact fun σ _ h => (hU σ _ h).mul (hV σ _ h)
  | succ q ih =>
    refine ⟨fun t ht => sum_zero _ fun p hp => ?_,fun t => legal_sum _ fun p _ =>
      ih (hU.unroll.2 _) (hV.unroll.2 _)⟩
    rw [Support.pairs_empty _ _ ht] at hp
    exact (Finset.notMem_empty p hp).elim
end Tree
end Hilbert16.Transfer
end
end -- module Hilbert16.Flags.RawProduct
section -- module Hilbert16.Flags.CutProduct
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Transfer.Support
open Expansion
variable {X : Type} {l : Filter X} {V : X → ℝ} {F G : X → ℂ}
  {S T : Support} {P Q : ℝ → X → ℂ}
public def Transitions (l : Filter X) (V : X → ℝ) (F : X → ℂ) (S : Support) (P : ℝ → X → ℂ) :=
  ∀ r : ℝ, Estimate l V (F - ∑ t ∈ S.cut r, P t) r
public def Orders (l : Filter X) (V : X → ℝ) (S : Support) (P : ℝ → X → ℂ) :=
  ∀ t ∈ S.set, ∀ b : ℝ, b < t → Estimate l V (P t) b
theorem Orders.pair (hP : Orders l V S P) (hQ : Orders l V T Q)
    {x y d : ℝ} (hx : x ∈ S.set) (hy : y ∈ T.set) (hd : d < x+y) :
    Estimate l V (P x * Q y) d := by
  let a := (d+x-y)/2
  have ha : a < x := by dsimp [a]; linarith
  have hb : d-a < y := by dsimp [a]; linarith
  simpa only [add_sub_cancel] using (hP x hx a ha).mul (hQ y hy (d-a) hb)
theorem Transitions.product (hF : Transitions l V F S P) (hG : Transitions l V G T Q)
    (hP : Orders l V S P) (hQ : Orders l V T Q) (hV : ∀ᶠ x in l, 0 ≤ V x) (d : ℝ) :
    Estimate l V (F*G - ∑ p ∈ S.below T d, P p.1 * Q p.2) d := by
  obtain ⟨a,ha⟩ := (S.finite.union T.finite).bddBelow
  have hS : a ∈ lowerBounds S.set := fun _ h => ha (.inl h)
  have hT : a ∈ lowerBounds T.set := fun _ h => ha (.inr h)
  let r := max (d-a+1) (d/2)
  have hr : d ≤ r+(a-1) := by unfold r; linarith only [le_max_left (d-a+1) (d/2)]
  have ht : d ≤ r+r := by unfold r; linarith only [le_max_right (d-a+1) (d/2)]
  let U := ∑ t ∈ S.cut r, P t
  let W := ∑ t ∈ T.cut r, Q t
  have hu : Estimate l V U (a-1) := Estimate.sum fun t hi =>
    hP t (mem_cut.mp hi).1 _ ((sub_one_lt a).trans_le (hS (mem_cut.mp hi).1))
  have hw : Estimate l V W (a-1) := Estimate.sum fun t hi =>
    hQ t (mem_cut.mp hi).1 _ ((sub_one_lt a).trans_le (hT (mem_cut.mp hi).1))
  have he : Estimate l V (F*G - U*W) d := by
    rw [show F*G - U*W = (F-U)*(G-W) + (F-U)*W + (G-W)*U from by ring]
    exact ((((hF r).mul (hG r)).weaken hV ht).add (((hF r).mul hw).weaken hV hr)).add
      (((hG r).mul hu).weaken hV hr)
  let Z := S.cut r ×ˢ T.cut r
  let B := S.below T d
  let g := fun p : ℝ × ℝ => P p.1 * Q p.2
  have hB : B ⊆ Z := S.below_subset T hS hT (by linarith)
  have hZ : ∑ p ∈ Z, g p = U*W := by
    unfold Z U W
    rw [Finset.sum_product,Finset.sum_mul_sum]
  have hv : Estimate l V (∑ p ∈ Z \ B, g p) d := by
    refine Estimate.sum fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1
    have hs := (mem_cut.mp h₁).1
    have ht := (mem_cut.mp h₂).1
    exact hP.pair hQ hs ht (lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hp).2
      ((S.mem_below T).mpr ⟨hs,ht,h⟩)))
  have hh := he.add hv
  rw [← hZ,← Finset.sum_sdiff hB,add_comm (∑ p ∈ Z \ B,g p),sub_add_eq_sub_sub,sub_add_cancel] at hh
  exact hh
end Hilbert16.Transfer.Support
end
end -- module Hilbert16.Flags.CutProduct
section -- module Hilbert16.Flags.CertifiedProduct
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} {ord : β × ℂ → Y}
namespace Moving
variable {i : Fin (n+1)}
public def piece (ord : β × ℂ → Y) (i : Fin (n+1)) (D : Tree n Y (q+1)) (t : ℝ) :=
  Expansion.weight (T.Z i) (-t) * T.eval ord (D.next t).root
lemma product_partial (D E : Tree n Y (q+1)) (d : ℝ) :
    T.partialSum ord i ((D.product E).support.cut d) (D.product E).next =
    ∑ a ∈ D.support.below E.support d, T.piece ord i D a.1 * T.piece ord i E a.2 := by
  rw [Support.below,Finset.sum_biUnion (D.support.disjoint E.support d)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change Expansion.weight (T.Z i) (-t) * T.eval ord
    (Tree.sum (D.support.pairs E.support t) fun u => (D.next u.1).product (E.next u.2)).root = _
  rw [Tree.sum_root,eval_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := ((D.support.mem_pairs E.support).mp ha).2.2
  rw [Tree.product_root,← he,neg_add,← Expansion.weight_mul]
  exact mul_mul_mul_comm _ _ _ _
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {hq : q+1 ≤ n+1} {ε : ℝ}
lemma piece_orders {D : Tree n Y (q+1)} (h : T.Fits ord D hq) (hl : D.Legal J)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    Support.Orders (T.points 0 (T.collar (top hq) ε)) (T.re (top hq)) D.support
      (T.piece ord (top hq) D) := by
  intro t _ a ha
  have hs := T.child_subexp (hq := hq) (h.unroll.2.1 t) (hl.unroll.2 t) hk ho he
  have hh : Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
      (Expansion.weight (T.Z (top hq)) (-t)) t := Expansion.weight_bound (.of_forall fun _ => le_rfl)
  rw [piece,mul_comm]
  exact hh.mul_subexponential hs ha
theorem fits_product {D E : Tree n Y q} {h : q ≤ n+1} (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hd : D.Legal J) (he : E.Legal J) (hf : T.Fits ord D h) (hg : T.Fits ord E h) :
    T.Fits ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [← (D.product E).step_eta]
    refine ⟨hf.row.mul hg.row,fun t => ?_,fun d ε hε => ?_⟩
    · refine T.fits_sum _ (J := J) (fun a _ => (hd.unroll.2 _).product (he.unroll.2 _))
        (fun a _ => ih (hd.unroll.2 _) (he.unroll.2 _) (hf.unroll.2.1 _) (hg.unroll.2.1 _))
    rw [product_partial,Tree.product_root]
    exact Support.Transitions.product (fun r => hf.unroll.2.2 r ε hε) (fun r => hg.unroll.2.2 r ε hε)
      (T.piece_orders hf hd hk ho hε) (T.piece_orders hg he hk ho hε)
      (((T.re_large _ 0).eventually_ge_atTop 0).filter_mono (T.collar_zone _ 0 hε)) d
end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {bg : Fin (n+1) → Y → ℂ}
  {D E : Tree n Y q} {h : q ≤ n+1}
theorem Certified.product (hf : L.Certified bg J D h) (hg : L.Certified bg J E h) :
    L.Certified bg J (D.product E) h := by
  refine ⟨hf.legal.product hg.legal,?_⟩
  filter_upwards [hf.fits,hg.fits] with A hd he
  intro β m _ B U p T ord K hK
  exact T.fits_product hK.subset hK.band hf.legal hg.legal (hd T hK) (he T hK)
theorem HoloAll.mul {F G : Point n Y → ℂ} (hf : L.HoloAll A bg J F) (hg : L.HoloAll A bg J G) :
    L.HoloAll A bg J (F*G) := by
  intro β m _ B U p T ord K hK
  filter_upwards [hf T hK,hg T hK] with x hd he
  exact hd.mul he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CertifiedProduct
section -- module Hilbert16.Flags.BandComposition
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.CauchyGreen
variable {I : Type} [Fintype I] [DecidableEq I]
theorem eval_complex (L : (I → ℂ) →L[ℂ] ℂ) (v : I → ℂ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  nth_rw 1 [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (v i) = v i • (Pi.single i 1 : I → ℂ) by simp [← Pi.single_smul]]
  rw [map_smul,smul_eq_mul,mul_comm]
theorem dbar_compose {G : I → ℂ → ℂ} {F : (I → ℂ) → ℂ} {z : ℂ}
    (hg : ∀ i, DifferentiableAt ℝ (G i) z) (hf : DifferentiableAt ℂ F (fun i => G i z)) :
    dbar (fun w => F (fun i => G i w)) z =
      ∑ i, fderiv ℂ F (fun j => G j z) (Pi.single i 1) * dbar (G i) z := by
  let L := fderiv ℂ F (fun j => G j z)
  have he (u) : fderiv ℝ (fun w => F (fun i => G i w)) z u = L (fun i => fderiv ℝ (G i) z u) := by
    have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp z
      (hasFDerivAt_pi.mpr fun i => (hg i).hasFDerivAt)
    exact congrArg (fun a => a u) hd.fderiv
  simp only [dbar,he]
  rw [eval_complex L,eval_complex L,Finset.mul_sum,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  unfold L
  ring
end Hilbert16.CauchyGreen
namespace Hilbert16.Flags.Layout.Moving
open CauchyGreen
variable {α β : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {k : ℕ} {O : β → Set ℂ} {i : Fin (n+1)}
lemma Costs.sum {I : Type} (s : Finset I) {G : I → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.Costs i k O (G j)) : T.Costs i k O (∑ j ∈ s, G j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero .rfl
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun u hu => h u (Finset.mem_insert_of_mem hu))
theorem PoleRegular.compose {I : Type} [Fintype I] {G : I → β × ℂ → ℂ}
    (hg : ∀ j, T.PoleRegular i k O (G j)) {K : Set (I → ℂ)} (hK : IsCompact K)
    (hv : ∀ᶠ x in T.points k O, (fun j => G j x) ∈ K) {F : (I → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ F K) : T.Regular i k O (fun x => F (fun j => G j x)) := by
  classical
  let v := fun x j => G j x
  have hs := eventually_all.mpr fun j => (hg j).smooth
  have hb (H : (I → ℂ) → ℂ) (hH : AnalyticOnNhd ℂ H K) : T.Growth i k O (H ∘ v) := by
    have ht : ContinuousOn (fun x => ‖H x‖) K :=
      fun _ h => (hH _ h).continuousAt.norm.continuousWithinAt
    obtain ⟨C,hC⟩ := (hK.image_of_continuousOn ht).bddAbove
    exact Growth.bounded (hv.mono fun _ h => hC (mem_image_of_mem _ h))
  let P := fun j y => fderiv ℂ F y (Pi.single j 1)
  have hp (j) : AnalyticOnNhd ℂ (P j) K := fun _ h =>
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : I → ℂ)).analyticAt _).comp (hf _ h).fderiv
  refine ⟨?_,hb F hf,(Costs.sum Finset.univ fun j _ => (hg j).costs.mul (hb _ (hp j))).congr ?_⟩
  · filter_upwards [hs,hv] with x hs hv
    exact ((hf _ hv).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ (contDiffAt_pi.mpr hs)
  filter_upwards [hs,hv] with x hs hv
  rw [Finset.sum_apply]
  exact (dbar_compose (fun j => (hs j).differentiableAt one_ne_zero) (hf _ hv).differentiableAt).symm
theorem Regular.compose {I : Type} [Fintype I] {G : I → β × ℂ → ℂ}
    (hg : ∀ j, T.Regular i k O (G j)) {K : Set (I → ℂ)} (hK : IsCompact K)
    (hv : ∀ᶠ x in T.points k O, (fun j => G j x) ∈ K) {F : (I → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ F K) : T.Regular i k O (fun x => F (fun j => G j x)) := by
  exact PoleRegular.compose (fun j => (hg j).pole) hK hv hf
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.BandComposition
section -- module Hilbert16.Flags.Substitute
noncomputable section
open Set
namespace Hilbert16.Flags.Spectrum
variable {n : ℕ} {I R : Type} [CommRing R] (S : Spectrum n)
variable {X Y : I → Series n R} {b : Series n R}
public def term (b : Series n R) (X : I → Series n R) : List I → Series n R
  | [] => b
  | i :: w => X i * term b X w
theorem term_eq (b : Series n R) (X : I → Series n R) (w : List I) :
    term b X w = b * (w.map X).prod := by
  induction w with
  | nil => simp [term]
  | cons i w ih => simp [term,ih,mul_left_comm]
theorem term_on (hb : S.On b) (hx : ∀ i, S.Increment (X i)) (w : List I) :
    S.On (term b X w) := by
  induction w with
  | nil => exact hb
  | cons i w ih => exact S.on_mul (hx i).1 ih
theorem term_positive (hb : S.On b) (hx : ∀ i, S.Increment (X i)) {w : List I}
    (h : w ≠ [] ∨ b.coeff 0 = 0) : S.Increment (term b X w) := by
  cases w with
  | nil => exact S.increment_of_zero hb (h.resolve_left (not_not.mpr rfl))
  | cons i w => exact S.mul_increment (hx i) (S.term_on hb hx w)
theorem term_permits (hb : S.On b) (hx : ∀ i, S.Increment (X i)) (w : List I)
    {a : Exponent n} (h : (term b X w).coeff a ≠ 0) : S.permits w a := by
  induction w generalizing a with
  | nil => exact hb h
  | cons i w ih =>
    have ht := S.term_on hb hx w
    obtain ⟨p,hp,q,hq,he⟩ := HahnSeries.support_mul_subset
      (x := (X i).val) (y := (term b X w).val) h
    exact ⟨(p,q),S.mem_splits.mpr ⟨(hx i).1 hp,ht hq,he⟩,(hx i).2.pos hp,ih hq⟩
theorem term_congr (hb : S.On b) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (w : List I) {a : Exponent n}
    (he : ∀ i p, p ≤ a → (X i).coeff p = (Y i).coeff p) :
    (term b X w).coeff a = (term b Y w).coeff a := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih =>
    rw [term,term,S.coeff_mul (hx i).1 (S.term_on hb hx w),
      S.coeff_mul (hy i).1 (S.term_on hb hy w)]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,hh⟩ := S.mem_splits.mp hp
    have h₁' : p.1 ≤ a := hh ▸ le_add_of_nonneg_right (S.nonneg h₂)
    have h₂' : p.2 ≤ a := hh ▸ le_add_of_nonneg_left (S.nonneg h₁)
    rw [he _ _ h₁',ih (fun j q hq => he j q (hq.trans h₂'))]
theorem term_strict (hb : S.On b) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (w : List I) (hw : ∀ i, w = [i] → b.coeff 0 = 0)
    {a : Exponent n} (he : ∀ i p, p < a → (X i).coeff p = (Y i).coeff p) :
    (term b X w).coeff a = (term b Y w).coeff a := by
  cases w with
  | nil => rfl
  | cons i w =>
    have ht : w ≠ [] ∨ b.coeff 0 = 0 := by
      by_cases h : w = []
      · exact .inr (hw i (by rw [h]))
      · exact .inl h
    have h₁ := S.term_positive hb hx ht
    have h₂ := S.term_positive hb hy ht
    rw [term,term,S.coeff_mul (hx i).1 h₁.1,S.coeff_mul (hy i).1 h₂.1]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hh := (S.mem_splits.mp hp).2.2
    rcases le_or_gt p.1 0 with hz | hpos
    · rw [(hx i).2 _ hz,(hy i).2 _ hz,zero_mul,zero_mul]
    rcases le_or_gt p.2 0 with hz | hpos'
    · rw [h₁.2 _ hz,h₂.2 _ hz,mul_zero,mul_zero]
    have h₁' : p.1 < a := hh ▸ lt_add_of_pos_right _ hpos'
    have h₂' : p.2 < a := hh ▸ lt_add_of_pos_left _ hpos
    rw [he _ _ h₁',S.term_congr hb hx hy w (fun j q hq => he j q (hq.trans_lt h₂'))]
variable [Finite I]
public def evaluate (B : List I → Series n R) (X : I → Series n R) : Series n R :=
  Series.ofCoeff (fun a => ∑ w ∈ S.words I a, (term (B w) X w).coeff a)
    (S.tree.mono (by
      intro a ha
      by_contra h
      exact ha (Finset.sum_eq_zero fun w hw => (h (S.mem_of_permits (S.mem_words.mp hw))).elim)))
theorem coeff_evaluate (B : List I → Series n R) (X : I → Series n R) (a : Exponent n) :
    (S.evaluate B X).coeff a = ∑ w ∈ S.words I a, (term (B w) X w).coeff a := rfl
theorem evaluate_on (B : List I → Series n R) (X : I → Series n R) :
    S.On (S.evaluate B X) := by
  intro a ha
  by_contra h
  exact ha (Finset.sum_eq_zero fun w hw => (h (S.mem_of_permits (S.mem_words.mp hw))).elim)
variable {B : List I → Series n R}
theorem coeff_evaluate_of_subset (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    (a : Exponent n) (J : Finset (List I)) (h : S.words I a ⊆ J) :
    (S.evaluate B X).coeff a = (∑ w ∈ J, term (B w) X w).coeff a := by
  rw [coeff_evaluate,Series.coeff_sum]
  exact Finset.sum_subset h fun w _ hn => Classical.byContradiction fun he =>
    hn (S.mem_words.mpr (S.term_permits (hb w) hx w he))
theorem evaluate_independent (T : Spectrum n) (hb : ∀ w, S.On (B w))
    (hx : ∀ i, S.Increment (X i)) (hb' : ∀ w, T.On (B w))
    (hx' : ∀ i, T.Increment (X i)) : S.evaluate B X = T.evaluate B X := by
  classical
  apply Series.ext
  intro a
  let J := S.words I a ∪ T.words I a
  rw [S.coeff_evaluate_of_subset hb hx a J Finset.subset_union_left,
    T.coeff_evaluate_of_subset hb' hx' a J Finset.subset_union_right]
theorem coeff_evaluate_zero (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i)) :
    (S.evaluate B X).coeff 0 = (B []).coeff 0 := by
  rw [coeff_evaluate]
  refine Finset.sum_eq_single [] (fun w _ h => ?_) (fun h => ?_)
  · exact (S.term_positive (hb w) hx (.inl h)).2 0 le_rfl
  · exact (h (S.mem_words.mpr S.M.zero_mem)).elim
theorem evaluate_increment (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    (h₀ : (B []).coeff 0 = 0) : S.Increment (S.evaluate B X) :=
  S.increment_of_zero (S.evaluate_on B X) ((S.coeff_evaluate_zero hb hx).trans h₀)
theorem evaluate_strict (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (h₁ : ∀ i, (B [i]).coeff 0 = 0)
    {a : Exponent n} (he : ∀ i p, p < a → (X i).coeff p = (Y i).coeff p) :
    (S.evaluate B X).coeff a = (S.evaluate B Y).coeff a := by
  rw [coeff_evaluate,coeff_evaluate]
  refine Finset.sum_congr rfl fun w _ => S.term_strict (hb w) hx hy w ?_ he
  rintro i rfl
  exact h₁ i
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.Substitute
section -- module Hilbert16.Flags.FormalRoot
noncomputable section
open Set
namespace Hilbert16.Flags.Spectrum
variable {n : ℕ} {I R : Type} [CommRing R] (S : Spectrum n)
public structure Regular (B : I → List I → Series n R) : Prop where
  supports : ∀ i w, S.On (B i w)
  constant : ∀ i, (B i []).coeff 0 = 0
  linear : ∀ i j, (B i [j]).coeff 0 = 0
public def fill (f : S.M → I → R) (i : I) : Series n R := by
  classical
  refine Series.ofCoeff (fun a => if h : a ∈ S.M ∧ 0 < a then f ⟨a,h.1⟩ i else 0)
    (S.tree.mono ?_)
  intro a ha
  by_contra he
  change a ∉ S.M at he
  exact ha (by simp [he])
theorem coeff_fill (f : S.M → I → R) (i : I) (a : S.M) (ha : 0 < a.val) :
    (S.fill f i).coeff a = f a i := by
  classical
  change (if h : a.val ∈ S.M ∧ 0 < a.val then f ⟨a.val,h.1⟩ i else 0) = _
  simp [ha]
theorem fill_increment (f : S.M → I → R) (i : I) : S.Increment (S.fill f i) := by
  classical
  have H (a) (ha : (S.fill f i).coeff a ≠ 0) : a ∈ S.M ∧ 0 < a := by
    by_contra h
    apply ha
    change (if h : a ∈ S.M ∧ 0 < a then f ⟨a,h.1⟩ i else 0) = 0
    simp [h]
  exact ⟨fun _ ha => (H _ ha).1, fun _ ha =>
    Classical.byContradiction fun hn => (H _ hn).2.not_ge ha⟩
theorem Increment.outside {S : Spectrum n} {x : Series n R}
    (h : S.Increment x) {a : Exponent n} (ha : ¬(a ∈ S.M ∧ 0 < a)) : x.coeff a = 0 :=
  Classical.byContradiction fun hh => ha ⟨h.1 hh,h.2.pos hh⟩
variable [Finite I] (B : I → List I → Series n R)
public def step (a : S.M) (p : ∀ b : S.M, b < a → I → R) : I → R :=
  fun i => (S.evaluate (B i) (S.fill (fun b => if h : b < a then p b h else 0))).coeff a
theorem wf : WellFounded (fun a b : S.M => a < b) := S.tree.isWF
public def recursion : S.M → I → R := S.wf.fix (S.step B)
public def root : I → Series n R := S.fill (S.recursion B)
theorem root_increment (i : I) : S.Increment (S.root B i) := S.fill_increment _ _
theorem root_eq (h : S.Regular B) (i : I) : S.root B i = S.evaluate (B i) (S.root B) := by
  apply Series.ext
  intro a
  have hr := S.root_increment B
  have hs := S.evaluate_increment (h.supports i) hr (h.constant i)
  by_cases ha : a ∈ S.M ∧ 0 < a
  swap
  · rw [(hr i).outside ha,hs.outside ha]
  let α : S.M := ⟨a,ha.1⟩
  let f := S.recursion B
  let g := fun b : S.M => if b < α then f b else 0
  have he : f α i = (S.evaluate (B i) (S.fill g)).coeff a :=
    congrFun (S.wf.fix_eq (S.step B) α) i
  calc
    (S.root B i).coeff a = f α i := S.coeff_fill f i α ha.2
    _ = (S.evaluate (B i) (S.fill g)).coeff a := he
    _ = _ := by
      refine S.evaluate_strict (h.supports i) (S.fill_increment g) hr (h.linear i) ?_
      intro j p hp
      by_cases hh : p ∈ S.M ∧ 0 < p
      · let β : S.M := ⟨p,hh.1⟩
        have hp' : β < α := hp
        exact (S.coeff_fill g j β hh.2).trans ((by simp [g,hp'] : g β j = f β j).trans
          (S.coeff_fill f j β hh.2).symm)
      · rw [(S.fill_increment g j).outside hh,(hr j).outside hh]
theorem root_unique (h : S.Regular B) (X : I → Series n R) (hx : ∀ i, S.Increment (X i))
    (he : ∀ i, X i = S.evaluate (B i) X) : X = S.root B := by
  have hr := S.root_increment B
  have H (a : Exponent n) (ha : a ∈ S.M) : ∀ i, (X i).coeff a = (S.root B i).coeff a := by
    refine S.tree.isWF.induction (P := fun a => ∀ i, (X i).coeff a = (S.root B i).coeff a)
      ha ?_
    intro p _ ih i
    rw [he i,S.root_eq B h i]
    refine S.evaluate_strict (h.supports i) hx hr (h.linear i) ?_
    intro j q hq
    by_cases hm : q ∈ S.M
    · exact ih q hm hq j
    · rw [(hx j).outside (fun hp => hm hp.1),(hr j).outside (fun hp => hm hp.1)]
  funext i
  apply Series.ext
  intro a
  by_cases ha : a ∈ S.M
  · exact H a ha i
  · rw [(hx i).outside (fun hp => ha hp.1),(hr i).outside (fun hp => ha hp.1)]
/-- The formal part of (7.18), after applying the inverse Jacobian. -/
theorem existsUnique_root (h : S.Regular B) :
    ∃! X : I → Series n R, (∀ i, S.Increment (X i)) ∧
      (∀ i, X i = S.evaluate (B i) X) :=
  ⟨S.root B,⟨S.root_increment B,S.root_eq B h⟩,fun X hx => S.root_unique B h X hx.1 hx.2⟩
theorem root_recursion (h : S.Regular B) (i : I) (a : Exponent n) :
    (S.root B i).coeff a = ∑ w ∈ S.words I a, (term (B i w) (S.root B) w).coeff a :=
  congrArg (fun x : Series n R => x.coeff a) (S.root_eq B h i)
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.FormalRoot
section -- module Hilbert16.Flags.Jacobian
noncomputable section
open Set
namespace Hilbert16.Flags.Spectrum
variable {n : ℕ} {I R : Type} [CommRing R] [Fintype I] (S : Spectrum n)
variable (J : Matrix I I R) (B : I → List I → Series n R)
public def mix (X : I → Series n R) (i : I) : Series n R :=
  ∑ j, Series.single 0 (J i j) * X j
theorem coeff_mix (X : I → Series n R) (i : I) (a : Exponent n) :
    (mix J X i).coeff a = J.mulVec (fun j => (X j).coeff a) i := by
  simp [mix,Series.coeff_sum,Series.coeff_single_mul,Matrix.mulVec,dotProduct]
theorem on_mix (X : I → Series n R) (hX : ∀ i, S.On (X i)) (i : I) :
    S.On (mix J X i) := by
  intro a ha
  by_contra hn
  have h (j) : (X j).coeff a = 0 := Classical.byContradiction fun he => hn (hX j he)
  apply ha
  simp [coeff_mix,Matrix.mulVec,dotProduct,h]
public def premul (i : I) (w : List I) : Series n R := mix J (fun j => B j w) i
theorem premul_regular (h : S.Regular B) : S.Regular (premul J B) where
  supports i w := S.on_mix J _ (fun j => h.supports j w) i
  constant i := by simp [premul,coeff_mix,Matrix.mulVec,dotProduct,h.constant]
  linear i j := by simp [premul,coeff_mix,Matrix.mulVec,dotProduct,h.linear]
theorem term_premul (X : I → Series n R) (i : I) (w : List I) :
    term (premul J B i w) X w = mix J (fun j => term (B j w) X w) i := by
  simp only [term_eq,premul,mix,Finset.sum_mul,mul_assoc]
theorem evaluate_premul (X : I → Series n R) (i : I) :
    S.evaluate (premul J B i) X = mix J (fun j => S.evaluate (B j) X) i := by
  apply Series.ext
  intro a
  simp only [coeff_evaluate,term_premul,coeff_mix,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_comm
public def Equation (X : I → Series n R) : Prop :=
  ∀ i, mix J X i + S.evaluate (B i) X = 0
variable [DecidableEq I]
theorem equation_iff (hJ : IsUnit J.det) (X : I → Series n R) :
    S.Equation J B X ↔ ∀ i, X i = S.evaluate (premul (-J⁻¹) B i) X := by
  let x (a : Exponent n) := fun i => (X i).coeff a
  let y (a : Exponent n) := fun i => (S.evaluate (B i) X).coeff a
  constructor
  · intro H i
    rw [S.evaluate_premul]
    apply Series.ext
    intro a
    rw [coeff_mix]
    have he : J.mulVec (x a) = -y a := by
      funext j
      have hh := congrArg (fun v : Series n R => v.coeff a) (H j)
      rw [Series.coeff_add,coeff_mix,Series.coeff_zero] at hh
      exact eq_neg_of_add_eq_zero_left hh
    have ht : x a = (-J⁻¹).mulVec (y a) := by
      rw [Matrix.neg_mulVec,← Matrix.mulVec_neg,← he,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul J hJ,Matrix.one_mulVec]
    exact congrFun ht i
  · intro H i
    apply Series.ext
    intro a
    rw [Series.coeff_add,coeff_mix,Series.coeff_zero]
    have he : x a = (-J⁻¹).mulVec (y a) := by
      funext j
      exact (congrArg (fun v : Series n R => v.coeff a)
        ((H j).trans (S.evaluate_premul _ B X j))).trans (coeff_mix _ _ _ _)
    have ht : J.mulVec (x a) = -y a := by
      rw [he,Matrix.neg_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv J hJ,Matrix.one_mulVec]
    exact add_eq_zero_iff_eq_neg.mpr (congrFun ht i)
public def implicitRoot : I → Series n R := S.root (premul (-J⁻¹) B)
theorem implicitRoot_increment (i : I) : S.Increment (S.implicitRoot J B i) :=
  S.root_increment _ i
theorem implicitRoot_eq (hJ : IsUnit J.det) (h : S.Regular B) :
    S.Equation J B (S.implicitRoot J B) :=
  (S.equation_iff J B hJ _).mpr (S.root_eq _ (S.premul_regular _ B h))
theorem existsUnique_implicitRoot (hJ : IsUnit J.det) (h : S.Regular B) :
    ∃! X : I → Series n R, (∀ i, S.Increment (X i)) ∧ S.Equation J B X :=
  ⟨S.implicitRoot J B, ⟨S.implicitRoot_increment J B,S.implicitRoot_eq J B hJ h⟩,
    fun X hX => S.root_unique _ (S.premul_regular _ B h) X hX.1
      ((S.equation_iff J B hJ X).mp hX.2)⟩
theorem implicitRoot_recursion (h : S.Regular B) (i : I) (a : Exponent n) :
    (S.implicitRoot J B i).coeff a =
      (-J⁻¹).mulVec (fun j => ∑ w ∈ S.words I a,
        (term (B j w) (S.implicitRoot J B) w).coeff a) i := by
  have he := S.root_eq _ (S.premul_regular (-J⁻¹) B h) i
  rw [S.evaluate_premul] at he
  exact (congrArg (fun v : Series n R => v.coeff a) he).trans (coeff_mix _ _ _ _)
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.Jacobian
section -- module Hilbert16.Flags.Parent
noncomputable section
open Set
namespace Hilbert16.Flags
namespace Exponent
public def rate (a : ℝ) : Exponent 1 := cons a 0
@[simp] theorem head_rate (a : ℝ) : head (rate a) = a := rfl
@[simp] theorem rate_head (a : Exponent 1) : rate (head a) = a :=
  inj rfl (Subsingleton.elim _ _)
@[simp] theorem rate_zero : rate 0 = 0 := cons_zero
theorem rate_add (a b : ℝ) : rate (a+b) = rate a + rate b := inj rfl (Subsingleton.elim _ _)
theorem rate_lt_rate {a b : ℝ} : rate a < rate b ↔ a < b := by
  constructor
  · intro h
    exact (cons_lt_cons.mp h).elim id fun hh => (lt_irrefl _ hh.2).elim
  · exact fun h => cons_lt_cons.mpr (.inl h)
theorem head_lt_head {a b : Exponent 1} : head a < head b ↔ a < b := by
  simpa using (rate_lt_rate (a := head a) (b := head b)).symm
theorem rate_injective : Function.Injective rate := fun _ _ h => congrArg head h
end Exponent
open Exponent
namespace Series
variable {n : ℕ} {R : Type} [CommRing R]
public def outer (x : Series (n+1) R) : Series 1 (Series n R) :=
  ofCoeff (fun a => x.child (head a)) (by
    refine ⟨x.leftFinite_child.mono ?_,fun _ => trivial⟩
    rintro _ ⟨a,ha,rfl⟩
    exact ha)
@[simp] theorem coeff_outer (x : Series (n+1) R) (a : Exponent 1) :
    x.outer.coeff a = x.child (head a) := rfl
public def flatten (x : Series 1 (Series n R)) : Series (n+1) R :=
  assemble (fun a => x.coeff (rate a)) (x.leftFinite.mono (fun a ha => ⟨rate a,ha,rfl⟩))
@[simp] theorem child_flatten (x : Series 1 (Series n R)) (a : ℝ) :
    x.flatten.child a = x.coeff (rate a) := child_assemble _ _ _
@[simp] theorem flatten_outer (x : Series (n+1) R) : x.outer.flatten = x :=
  child_ext fun _ => by simp
@[simp] theorem outer_flatten (x : Series 1 (Series n R)) : x.flatten.outer = x :=
  ext fun _ => by simp
theorem outer_mul (x y : Series (n+1) R) : (x*y).outer = x.outer * y.outer := by
  apply ext
  intro a
  rw [coeff_outer,child_mul,coeff_mul]
  refine Finset.sum_bij' (fun p _ => (rate p.1,rate p.2))
    (fun p _ => (head p.1,head p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂,he⟩ := mem_childPairs.mp hp
    exact mem_pairs.mpr ⟨mem_children.mp h₁,mem_children.mp h₂,by simp [← rate_add,he]⟩
  · intro p hp
    obtain ⟨h₁,h₂,he⟩ := mem_pairs.mp hp
    exact mem_childPairs.mpr ⟨mem_children.mpr h₁,mem_children.mpr h₂,congrArg head he⟩
  · intro p _; simp
  · intro p _; simp
  · intro p _; rfl
public def parentEquiv (n : ℕ) (R : Type) [CommRing R] :
    Series (n+1) R ≃+* Series 1 (Series n R) where
  toFun := outer
  invFun := flatten
  left_inv := flatten_outer
  right_inv := outer_flatten
  map_add' _ _ := ext fun _ => child_add _ _ _
  map_mul' := outer_mul
theorem outer_positive_iff (x : Series (n+1) R) :
    x.outer.Positive ↔ ∀ a ≤ 0, x.child a = 0 := by
  constructor
  · intro h a ha
    refine h (rate a) (le_of_not_gt fun hh => ?_)
    exact ha.not_gt (head_lt_head.mpr hh)
  · intro h a ha
    refine h (head a) (le_of_not_gt fun hh => ?_)
    exact ha.not_gt (head_lt_head.mp hh)
end Series
namespace Spectrum
variable {n : ℕ} {R I : Type} [CommRing R] [Fintype I] [DecidableEq I]
/-- Corrections to the current rate have *strictly positive first
exponent*. At each such exponent, lower rates can have arbitrary
signed exponents. -/
theorem existsUnique_frozen (S : Spectrum 1) (J : Matrix I I (Series n R))
    (B : I → List I → Series 1 (Series n R)) (hJ : IsUnit J.det) (h : S.Regular B) :
    ∃! X : I → Series (n+1) R, (∀ i, S.Increment (X i).outer) ∧
      S.Equation J B (fun i => (X i).outer) := by
  obtain ⟨Y,hY,hu⟩ := S.existsUnique_implicitRoot J B hJ h
  refine ⟨fun i => (Y i).flatten,by simpa using hY,?_⟩
  intro X hX
  have he := hu (fun i => (X i).outer) hX
  funext i
  simpa using congrArg Series.flatten (congrFun he i)
end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Parent
section -- module Hilbert16.Flags.FormalResidual
noncomputable section
open Set
namespace Hilbert16.Flags
open Exponent
namespace Series
variable {n : ℕ} {R : Type} [CommRing R]
public def clip (T : Finset (Exponent n)) (x : Series n R) : Series n R :=
  ∑ a ∈ T, single a (x.coeff a)
@[simp] theorem coeff_clip (T : Finset (Exponent n)) (x : Series n R) (a : Exponent n) :
    (clip T x).coeff a = if a ∈ T then x.coeff a else 0 := by
  simp [clip,coeff_sum,coeff_single]
theorem support_clip (T : Finset (Exponent n)) (x : Series n R) :
    (clip T x).support ⊆ x.support :=
  fun _ h he => h (by simp [he])
theorem finite_clip (T : Finset (Exponent n)) (x : Series n R) : (clip T x).support.Finite :=
  T.finite_toSet.subset fun a h => Classical.byContradiction fun he =>
    h (by simp [show a ∉ T from he])
end Series
namespace Spectrum
variable {n : ℕ} {I R : Type} [CommRing R]
theorem term_congr₂ (S : Spectrum n) {X Y : I → Series n R} {b c : Series n R}
    (hb : S.On b) (hc : S.On c) (hx : ∀ i, S.Increment (X i))
    (hy : ∀ i, S.Increment (Y i)) (w : List I) {a : Exponent n}
    (hbc : ∀ p ≤ a, b.coeff p = c.coeff p)
    (he : ∀ i p, p ≤ a → (X i).coeff p = (Y i).coeff p) :
    (term b X w).coeff a = (term c Y w).coeff a := by
  induction w generalizing a with
  | nil => exact hbc _ le_rfl
  | cons i w ih =>
    rw [term,term,S.coeff_mul (hx i).1 (S.term_on hb hx w),
      S.coeff_mul (hy i).1 (S.term_on hc hy w)]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,hh⟩ := S.mem_splits.mp hp
    have h₁' : p.1 ≤ a := hh ▸ le_add_of_nonneg_right (S.nonneg h₂)
    have h₂' : p.2 ≤ a := hh ▸ le_add_of_nonneg_left (S.nonneg h₁)
    rw [he _ _ h₁',ih (fun q hq => hbc q (hq.trans h₂')) (fun j q hq => he j q (hq.trans h₂'))]
variable (S : Spectrum 1)
theorem finite_below (κ : ℝ) : {a : Exponent 1 | a ∈ S.M ∧ head a < κ}.Finite := by
  refine ((S.tree.1 κ).image rate).subset ?_
  exact fun a ha => ⟨head a,⟨mem_image_of_mem _ ha.1,ha.2.le⟩,rate_head a⟩
public def below (κ : ℝ) : Finset (Exponent 1) := (S.finite_below κ).toFinset
theorem mem_below {κ : ℝ} {a : Exponent 1} : a ∈ S.below κ ↔ a ∈ S.M ∧ head a < κ :=
  Set.Finite.mem_toFinset _
public def truncate (κ : ℝ) (x : Series 1 R) : Series 1 R := Series.clip (S.below κ) x
theorem on_truncate {x : Series 1 R} (hx : S.On x) (κ : ℝ) : S.On (S.truncate κ x) :=
  (Series.support_clip _ _).trans hx
theorem increment_truncate {x : Series 1 R} (hx : S.Increment x) (κ : ℝ) :
    S.Increment (S.truncate κ x) :=
  ⟨S.on_truncate hx.1 κ,fun a ha => by simp [truncate,hx.2 a ha]⟩
theorem coeff_truncate {x : Series 1 R} (hx : S.On x) {κ : ℝ} {a : Exponent 1}
    (ha : head a < κ) : (S.truncate κ x).coeff a = x.coeff a := by
  by_cases hh : x.coeff a = 0
  · simp [truncate,hh]
  · simp [truncate,S.mem_below.mpr ⟨hx hh,ha⟩]
public def budget (I : Type) [Finite I] (κ : ℝ) : Finset (List I) := by
  classical
  exact (S.below κ).biUnion (S.words I)
theorem words_subset_budget [Finite I] {κ : ℝ} {a : Exponent 1}
    (ha : head a < κ) : S.words I a ⊆ S.budget I κ := by
  classical
  intro w hw
  exact Finset.mem_biUnion.mpr ⟨a,S.mem_below.mpr ⟨S.mem_of_permits (S.mem_words.mp hw),ha⟩,hw⟩
public def polynomial (κ : ℝ) (W : Finset (List I)) (B : List I → Series 1 R)
    (X : I → Series 1 R) : Series 1 R :=
  ∑ w ∈ W, term (S.truncate κ (B w)) (fun j => S.truncate κ (X j)) w
theorem coeff_polynomial [Finite I] {B : List I → Series 1 R} {X : I → Series 1 R}
    (hb : ∀ w, S.On (B w)) (hx : ∀ i, S.Increment (X i))
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) {a : Exponent 1}
    (ha : head a < κ) : (S.polynomial κ W B X).coeff a = (S.evaluate B X).coeff a := by
  have ht (p : Exponent 1) (hp : p ≤ a) : head p < κ :=
    lt_of_le_of_lt (le_of_not_gt (fun h => hp.not_gt (head_lt_head.mp h))) ha
  rw [polynomial,S.coeff_evaluate_of_subset hb hx a W ((S.words_subset_budget ha).trans hW),
    Series.coeff_sum,Series.coeff_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact S.term_congr₂ (S.on_truncate (hb w) κ) (hb w) (fun j => S.increment_truncate (hx j) κ)
    hx w (fun p hp => S.coeff_truncate (hb w) (ht p hp))
    (fun j p hp => S.coeff_truncate (hx j).1 (ht p hp))
variable [Fintype I] (J : Matrix I I R) (B : I → List I → Series 1 R)
public def residual (κ : ℝ) (W : Finset (List I)) (X : I → Series 1 R) (i : I) : Series 1 R :=
  mix J (fun j => S.truncate κ (X j)) i + S.polynomial κ W (B i) X
theorem coeff_residual {X : I → Series 1 R} (hx : ∀ i, S.Increment (X i))
    (he : S.Equation J B X) (hb : ∀ i w, S.On (B i w))
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) (i : I) {a : Exponent 1}
    (ha : head a < κ) : (S.residual J B κ W X i).coeff a = 0 := by
  have ht : (fun j => (S.truncate κ (X j)).coeff a) = fun j => (X j).coeff a :=
    funext fun j => S.coeff_truncate (hx j).1 ha
  rw [residual,Series.coeff_add,coeff_mix,ht,← coeff_mix,S.coeff_polynomial (hb i) hx hW ha,
    ← Series.coeff_add,he i,Series.coeff_zero]
theorem implicitRoot_residual [DecidableEq I] (hJ : IsUnit J.det) (h : S.Regular B)
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) (i : I) {a : Exponent 1}
    (ha : head a < κ) : (S.residual J B κ W (S.implicitRoot J B) i).coeff a = 0 :=
  S.coeff_residual J B (S.implicitRoot_increment J B) (S.implicitRoot_eq J B hJ h) h.supports hW i ha
end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.FormalResidual
section -- module Hilbert16.Flags.Surrogate
noncomputable section
namespace Hilbert16.Flags
open Exponent
public abbrev FiniteSeries (n : ℕ) (R : Type) [CommRing R] := AddMonoidAlgebra R (Exponent n)
namespace FiniteSeries
variable {n : ℕ} {R T : Type} [CommRing R] [CommRing T]
public def evaluate (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T) :
    FiniteSeries n R →+* T :=
  AddMonoidAlgebra.liftNCRingHom φ χ fun _ _ => Commute.all _ _
@[simp] theorem evaluate_single (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T)
    (a : Exponent n) (r : R) :
    evaluate φ χ (AddMonoidAlgebra.single a r) = φ r * χ (.ofAdd a) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _
theorem evaluate_sum (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T)
    (p : FiniteSeries n R) :
    evaluate φ χ p = ∑ a ∈ p.coeff.support, φ (p.coeff a) * χ (.ofAdd a) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  simp only [Finsupp.sum,map_sum,evaluate_single]
public def embedCoeff (n : ℕ) (R : Type) [CommRing R] : R →+* Series n R where
  toFun := Series.single 0
  map_zero' := Series.ext fun _ => by simp
  map_one' := Series.single_zero_one
  map_add' r s := Series.ext fun a => by by_cases h : a = 0 <;> simp [h]
  map_mul' r s := by rw [Series.single_mul_single,zero_add]
public def monomial (n : ℕ) (R : Type) [CommRing R] :
    Multiplicative (Exponent n) →* Series n R where
  toFun a := Series.single a.toAdd 1
  map_one' := Series.single_zero_one
  map_mul' a b := by
    rw [Series.single_mul_single,mul_one]
    rfl
public def toSeries (n : ℕ) (R : Type) [CommRing R] : FiniteSeries n R →+* Series n R :=
  evaluate (embedCoeff n R) (monomial n R)
@[simp] theorem toSeries_single (a : Exponent n) (r : R) :
    toSeries n R (AddMonoidAlgebra.single a r) = Series.single a r := by
  rw [toSeries,evaluate_single]
  change Series.single 0 r * Series.single a 1 = _
  rw [Series.single_mul_single,zero_add,mul_one]
theorem coeff_toSeries (p : FiniteSeries n R) (a : Exponent n) :
    (toSeries n R p).coeff a = p.coeff a := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single b r => by_cases h : a = b <;> simp [h]
theorem toSeries_injective : Function.Injective (toSeries n R) := by
  intro x y h
  ext a
  simpa only [coeff_toSeries] using congrArg (fun x : Series n R => x.coeff a) h
public def cut (U : Finset (Exponent n)) (x : Series n R) : FiniteSeries n R :=
  ∑ a ∈ U, AddMonoidAlgebra.single a (x.coeff a)
@[simp] theorem toSeries_cut (U : Finset (Exponent n)) (x : Series n R) :
    toSeries n R (cut U x) = Series.clip U x := by
  simp [cut,Series.clip,map_sum]
theorem evaluate_cut (φ : R →+* T) (χ : Multiplicative (Exponent n) →* T)
    (U : Finset (Exponent n)) (x : Series n R) :
    evaluate φ χ (cut U x) = ∑ a ∈ U, φ (x.coeff a) * χ (.ofAdd a) := by
  simp only [cut,map_sum,evaluate_single]
end FiniteSeries
namespace Spectrum
open FiniteSeries
variable {I R : Type} [CommRing R] [Fintype I] (S : Spectrum 1)
variable (J : Matrix I I R) (B : I → List I → Series 1 R)
public def surrogate (κ : ℝ) (W : Finset (List I)) (X : I → Series 1 R) (i : I) : FiniteSeries 1 R :=
  let d := fun j => cut (S.below κ) (X j)
  (∑ j, AddMonoidAlgebra.single 0 (J i j) * d j) +
    ∑ w ∈ W, cut (S.below κ) (B i w) * (w.map d).prod
theorem toSeries_surrogate (κ : ℝ) (W : Finset (List I)) (X : I → Series 1 R) (i : I) :
    toSeries 1 R (S.surrogate J B κ W X i) = S.residual J B κ W X i := by
  simp only [surrogate,map_add,map_sum,map_mul,toSeries_single,toSeries_cut,map_list_prod,
    List.map_map,Function.comp_def,residual,mix,polynomial,term_eq,truncate]
theorem surrogate_lower [DecidableEq I] (hJ : IsUnit J.det) (h : S.Regular B)
    {κ : ℝ} {W : Finset (List I)} (hW : S.budget I κ ⊆ W) (i : I) {a : Exponent 1}
    (ha : a ∈ (S.surrogate J B κ W (S.implicitRoot J B) i).coeff.support) :
    κ ≤ head a := by
  by_contra! he
  apply Finsupp.mem_support_iff.mp ha
  rw [← coeff_toSeries,toSeries_surrogate,S.implicitRoot_residual J B hJ h hW i he]
theorem evaluate_surrogate {T : Type} [CommRing T] (φ : R →+* T)
    (χ : Multiplicative (Exponent 1) →* T) (κ : ℝ) (W : Finset (List I))
    (X : I → Series 1 R) (i : I) :
    let D := fun x => FiniteSeries.evaluate φ χ (cut (S.below κ) x)
    FiniteSeries.evaluate φ χ (S.surrogate J B κ W X i) =
      (∑ j, φ (J i j) * D (X j)) + ∑ w ∈ W, D (B i w) * (w.map (fun j => D (X j))).prod := by
  simp [surrogate,map_sum,map_list_prod,List.map_map,Function.comp_def]
end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Surrogate
section -- module Hilbert16.Flags.CompareRoot
noncomputable section
namespace Hilbert16.Flags
/-- A multiplicative filtration by lower bounds for decay rates. -/
public structure Grade (T : Type) [CommRing T] where
  holds : ℝ → T → Prop
  weaken : ∀ {a b t}, holds a t → b ≤ a → holds b t
  zero : ∀ a, holds a 0
  one : holds 0 1
  add : ∀ {a u v}, holds a u → holds a v → holds a (u+v)
  neg : ∀ {a u}, holds a u → holds a (-u)
  mul : ∀ {a b u v}, holds a u → holds b v → holds (a+b) (u*v)
namespace Grade
variable {I T : Type} [CommRing T] (G : Grade T) {a b c : ℝ} {u v : T}
theorem sub (hu : G.holds a u) (hv : G.holds a v) : G.holds a (u-v) := by
  rw [sub_eq_add_neg]
  exact G.add hu (G.neg hv)
theorem left (hu : G.holds 0 u) (hv : G.holds a v) : G.holds a (u*v) := by
  simpa only [zero_add] using G.mul hu hv
theorem right (hu : G.holds a u) (hv : G.holds 0 v) : G.holds a (u*v) := by
  simpa only [add_zero] using G.mul hu hv
theorem sum {W : Finset I} {f : I → T} (h : ∀ i ∈ W, G.holds a (f i)) :
    G.holds a (∑ i ∈ W, f i) := by
  classical
  induction W using Finset.induction with
  | empty => simpa using G.zero a
  | insert i W hi ih =>
    rw [Finset.sum_insert hi]
    exact G.add (h _ (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
variable {x y : I → T}
theorem word (hx : ∀ i, G.holds 0 (x i)) (w : List I) : G.holds 0 (w.map x).prod := by
  induction w with
  | nil => exact G.one
  | cons i w ih => exact G.left (hx i) ih
theorem difference (hx : ∀ i, G.holds 0 (x i)) (hy : ∀ i, G.holds 0 (y i))
    (hd : ∀ i, G.holds a (x i - y i)) (w : List I) :
    G.holds a ((w.map x).prod - (w.map y).prod) := by
  induction w with
  | nil => simpa using G.zero a
  | cons i w ih =>
    have H := G.add (G.right (hd i) (G.word hx w)) (G.left (hy i) ih)
    simpa only [List.map_cons,List.prod_cons,sub_mul,mul_sub,sub_add_sub_cancel] using H
theorem difference_gain {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ i, G.holds δ (x i))
    (hy : ∀ i, G.holds δ (y i)) (hd : ∀ i, G.holds a (x i - y i)) (w : List I)
    (hu : G.holds 0 u) (hw : ∀ i, w = [i] → G.holds δ u) :
    G.holds (a+δ) (u * (w.map x).prod - u * (w.map y).prod) := by
  rw [← mul_sub]
  have h₁ (i) := G.weaken (hx i) hδ
  have h₂ (i) := G.weaken (hy i) hδ
  cases w with
  | nil => simpa using G.zero (a+δ)
  | cons i w =>
    cases w with
    | nil =>
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rw [add_comm]
      exact G.mul (hw i rfl) (hd i)
    | cons j w =>
      apply G.left hu
      have H := G.mul (hy i) (G.difference h₁ h₂ hd (j :: w))
      rw [add_comm δ] at H
      have H' := G.add (G.mul (hd i) (G.right (hx j) (G.word h₁ w))) H
      simpa only [List.map_cons,List.prod_cons,sub_mul,mul_sub,sub_add_sub_cancel] using H'
variable [Fintype I]
theorem mulVec (J : Matrix I I T) (hJ : ∀ i j, G.holds 0 (J i j))
    (hx : ∀ i, G.holds a (x i)) (i : I) : G.holds a (J.mulVec x i) :=
  G.sum fun j _ => G.left (hJ i j) (hx j)
public def polyValue (J : Matrix I I T) (W : Finset (List I)) (B : I → List I → T)
    (x : I → T) (i : I) : T :=
  J.mulVec x i + ∑ w ∈ W, B i w * (w.map x).prod
variable [DecidableEq I] (J A : Matrix I I T) (W : Finset (List I)) (B : I → List I → T)
theorem compare {δ : ℝ} (hδ : 0 < δ) (hJ : A * J = 1) (hA : ∀ i j, G.holds 0 (A i j))
    (hB : ∀ i w, w ∈ W → G.holds 0 (B i w))
    (hl : ∀ i j, [j] ∈ W → G.holds δ (B i [j]))
    (hx : ∀ i, G.holds δ (x i)) (hy : ∀ i, G.holds δ (y i))
    (hr : ∀ i, G.holds a (polyValue J W B x i - polyValue J W B y i)) :
    ∀ i, G.holds a (x i - y i) := by
  have step (b c : ℝ) (hc : c ≤ a) (hc' : c ≤ b+δ)
      (hb : ∀ i, G.holds b (x i-y i)) : ∀ i, G.holds c (x i-y i) := by
    have hgain (i : I) (w : List I) (hw : w ∈ W) :
        G.holds c (B i w * (w.map x).prod - B i w * (w.map y).prod) := by
      apply G.weaken _ hc'
      apply G.difference_gain hδ.le hx hy hb w (hB i w hw)
      rintro j rfl
      exact hl i j hw
    have hlinear (i : I) : G.holds c (J.mulVec (x-y) i) := by
      have H := G.sub (G.weaken (hr i) hc) (G.sum (hgain i))
      rw [Matrix.mulVec_sub,Pi.sub_apply]
      rw [Finset.sum_sub_distrib,polyValue,polyValue] at H
      convert H using 1
      abel
    intro i
    have H := G.mulVec A hA hlinear i
    rwa [Matrix.mulVec_mulVec,hJ,Matrix.one_mulVec,Pi.sub_apply] at H
  have H (k : ℕ) (c : ℝ) (hca : c ≤ a) (hck : c ≤ k*δ) : ∀ i, G.holds c (x i-y i) := by
    induction k generalizing c with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hck
      exact fun i => G.weaken (G.sub (hx i) (hy i)) (hck.trans hδ.le)
    | succ k ih =>
      apply step (c-δ) c hca (by linarith)
      refine ih _ (by linarith) ?_
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hck
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (a / δ)
  exact H k _ le_rfl ((div_lt_iff₀ hδ).mp hk).le
end Grade
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.CompareRoot
section -- module Hilbert16.Flags.Recipes
noncomputable section
namespace Hilbert16.Flags
open Exponent
namespace Series
variable {n : ℕ} {R : Type} [CommRing R]
public def overSub (n : ℕ) (H : Subring R) : Subring (Series n R) where
  carrier := {x | ∀ a, x.coeff a ∈ H}
  zero_mem' := fun _ => H.zero_mem
  one_mem' := by
    intro a
    rw [← single_zero_one,coeff_single]
    split <;> simp
  add_mem' hx hy := fun a => H.add_mem (hx a) (hy a)
  neg_mem' hx := fun a => H.neg_mem (hx a)
  mul_mem' {x y} hx hy := by
    intro a
    rw [coeff_mul]
    exact H.sum_mem fun p _ => H.mul_mem (hx p.1) (hy p.2)
theorem single_mem_over (H : Subring R) (a : Exponent n) {r : R} (hr : r ∈ H) :
    single a r ∈ overSub n H := by
  intro b
  rw [coeff_single]
  split <;> simp [hr]
theorem clip_mem_over (H : Subring R) (U : Finset (Exponent n)) (x : Series n R)
    (h : ∀ a ∈ U, x.coeff a ∈ H) : clip U x ∈ overSub n H :=
  (overSub n H).sum_mem fun a ha => single_mem_over H a (h a ha)
end Series
namespace Spectrum
variable {n : ℕ} {I R : Type} [CommRing R] (H : Subring R)
theorem term_mem_over {b : Series n R} {X : I → Series n R} (hb : b ∈ Series.overSub n H)
    (hx : ∀ i, X i ∈ Series.overSub n H) (w : List I) : term b X w ∈ Series.overSub n H := by
  induction w with
  | nil => exact hb
  | cons i w ih => exact (Series.overSub n H).mul_mem (hx i) ih
variable [Fintype I] (S : Spectrum 1) (J : Matrix I I R) (B : I → List I → Series 1 R)
  {κ : ℝ} {W : Finset (List I)}
theorem surrogate_mem {X : I → Series 1 R} (hj : ∀ i j, J i j ∈ H)
    (hb : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, (B i w).coeff a ∈ H)
    (hx : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ H) (i : I) (a : Exponent 1) :
    (S.surrogate J B κ W X i).coeff a ∈ H := by
  rw [← FiniteSeries.coeff_toSeries,toSeries_surrogate]
  have hd (j) : S.truncate κ (X j) ∈ Series.overSub 1 H := Series.clip_mem_over _ _ _ (hx j)
  have he : S.residual J B κ W X i ∈ Series.overSub 1 H := by
    apply (Series.overSub 1 H).add_mem
    · exact (Series.overSub 1 H).sum_mem fun j _ =>
        (Series.overSub 1 H).mul_mem (Series.single_mem_over _ _ (hj i j)) (hd j)
    · exact (Series.overSub 1 H).sum_mem fun w hw =>
        term_mem_over _ (Series.clip_mem_over _ _ _ (hb i w hw)) hd w
  exact he a
theorem implicitRoot_mem [DecidableEq I] (h : S.Regular B) (hW : S.budget I κ ⊆ W)
    (hj : ∀ i j, J⁻¹ i j ∈ H)
    (hb : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, (B i w).coeff a ∈ H) :
    ∀ i, ∀ a ∈ S.below κ, (S.implicitRoot J B i).coeff a ∈ H := by
  let X := S.implicitRoot J B
  have hx := S.implicitRoot_increment J B
  suffices he : ∀ a ∈ S.M, head a < κ → ∀ i, (X i).coeff a ∈ H by
    exact fun i a ha => he a (S.mem_below.mp ha).1 (S.mem_below.mp ha).2 i
  intro a ha
  refine S.tree.isWF.induction (P := fun b => head b < κ → ∀ i, (X i).coeff b ∈ H) ha ?_
  intro p _ ih hp i
  let Y := fun j => S.truncate (head p) (X j)
  have hy : ∀ j, S.Increment (Y j) := fun j => S.increment_truncate (hx j) _
  have hyo (j) : Y j ∈ Series.overSub 1 H := by
    apply Series.clip_mem_over
    intro q hq
    obtain ⟨hq,hq'⟩ := S.mem_below.mp hq
    exact ih q hq (head_lt_head.mp hq') (hq'.trans hp) j
  have hterm (j : I) (w : List I) (hw : w ∈ S.words I p) :
      (term (B j w) X w).coeff p ∈ H := by
    have hww := hW (S.words_subset_budget hp hw)
    have ht := S.term_strict (h.supports j w) hx hy w (by rintro k rfl; exact h.linear j k)
      (a := p) (fun l q hq => (S.coeff_truncate (hx l).1 (head_lt_head.mpr hq)).symm)
    have hc := S.term_congr₂ (h.supports j w) (S.on_truncate (h.supports j w) κ)
      hy hy w (a := p) (fun q hq => (S.coeff_truncate (h.supports j w)
        (lt_of_le_of_lt (le_of_not_gt (fun hlt => hq.not_gt (head_lt_head.mp hlt))) hp)).symm)
      (fun _ _ _ => rfl)
    have hy' := term_mem_over H (Series.clip_mem_over H _ _ (hb j w hww)) hyo w
    exact (ht.trans hc).symm ▸ hy' p
  change (S.implicitRoot J B i).coeff p ∈ H
  rw [S.implicitRoot_recursion J B h i p]
  exact H.sum_mem fun j _ => H.mul_mem (H.neg_mem (hj i j)) (H.sum_mem (hterm j))
end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Recipes
section -- module Hilbert16.Flags.Frozen
noncomputable section
namespace Hilbert16.Flags
open Exponent
variable {R T : Type} [CommRing R] [CommRing T]
public def Grade.slow (G : Grade T) (φ : R →+* T) : Subring R where
  carrier := {r | G.holds 0 (φ r)}
  zero_mem' := by simpa using G.zero 0
  one_mem' := by simpa using G.one
  add_mem' := by intro x y h₁ h₂; simpa using G.add h₁ h₂
  neg_mem' := by intro x h; simpa using G.neg h
  mul_mem' := by intro x y h₁ h₂; simpa using G.left h₁ h₂
namespace Spectrum
variable (S : Spectrum 1) {I : Type} [Fintype I] [DecidableEq I]
variable (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T) (κ : ℝ)
variable (J : Matrix I I R) (B : I → List I → Series 1 R) (W : Finset (List I))
public def value (x : Series 1 R) : T :=
  FiniteSeries.evaluate φ χ (FiniteSeries.cut (S.below κ) x)
theorem value_eq (x : Series 1 R) :
    S.value φ χ κ x = ∑ a ∈ S.below κ, φ (x.coeff a) * χ (.ofAdd a) :=
  FiniteSeries.evaluate_cut _ _ _ _
public def model := Grade.polyValue (φ.mapMatrix J) W (fun i w => S.value φ χ κ (B i w))
public def approximation (i : I) := S.value φ χ κ (S.implicitRoot J B i)
theorem model_eq (i : I) :
    S.model φ χ κ J B W (S.approximation φ χ κ J B) i =
      FiniteSeries.evaluate φ χ (S.surrogate J B κ W (S.implicitRoot J B) i) :=
  (S.evaluate_surrogate J B φ χ κ W (S.implicitRoot J B) i).symm
variable {φ χ κ J B W}
public structure Bounds (G : Grade T) (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T)
    (κ : ℝ) (J : Matrix I I R) (B : I → List I → Series 1 R) (W : Finset (List I)) : Prop where
  monomial : ∀ a, G.holds (head a) (χ (.ofAdd a))
  jacobian : ∀ i j, J i j ∈ G.slow φ
  inverse : ∀ i j, J⁻¹ i j ∈ G.slow φ
  coefficient : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, (B i w).coeff a ∈ G.slow φ
variable {G : Grade T} (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
  (hb : S.Bounds G φ χ κ J B W)
include h hW hJ hb
theorem model_bound (i : I) :
    G.holds κ (S.model φ χ κ J B W (S.approximation φ χ κ J B) i) := by
  have hx := S.implicitRoot_mem (G.slow φ) J B h hW hb.inverse hb.coefficient
  rw [model_eq,FiniteSeries.evaluate_sum]
  apply G.sum
  intro a ha
  exact G.weaken (G.left (S.surrogate_mem _ J B hb.jacobian hb.coefficient hx i a)
    (hb.monomial a)) (S.surrogate_lower J B hJ h hW i ha)
omit h hW hJ in
theorem value_bound {x : Series 1 R} {b : ℝ}
    (hc : ∀ a ∈ S.below κ, x.coeff a ∈ G.slow φ)
    (hx : ∀ a ∈ S.below κ, x.coeff a ≠ 0 → b ≤ head a) : G.holds b (S.value φ χ κ x) := by
  rw [value_eq]
  apply G.sum
  intro a ha
  by_cases hz : x.coeff a = 0
  · simpa [hz] using G.zero b
  · exact G.weaken (G.left (hc a ha) (hb.monomial a)) (hx a ha hz)
omit h hW hJ hb in
theorem gap : ∃ δ > 0, ∀ a ∈ S.M, 0 < a → δ ≤ head a := by
  obtain ⟨δ,hδ,hd⟩ := S.tree.1.gap
  exact ⟨δ,hδ,fun a ha hp => hd _ (Set.mem_image_of_mem _ ha) (head_lt_head.mpr hp)⟩
omit h hW hJ in
theorem value_positive {x : Series 1 R} {b : ℝ}
    (hd : ∀ a ∈ S.M, 0 < a → b ≤ head a) (hx : x.Positive)
    (hc : ∀ a ∈ S.below κ, x.coeff a ∈ G.slow φ) : G.holds b (S.value φ χ κ x) :=
  S.value_bound hb hc fun a ha he => hd a (S.mem_below.mp ha).1 (hx.pos he)
omit hJ in
theorem approximation_bound {δ : ℝ} (hd : ∀ a ∈ S.M, 0 < a → δ ≤ head a) (i : I) :
    G.holds δ (S.approximation φ χ κ J B i) :=
  S.value_positive hb hd (S.implicitRoot_increment J B i).2
    (S.implicitRoot_mem _ J B h hW hb.inverse hb.coefficient i)
/-- The true displacement is tested in the *same* finite surrogate.
Its residual estimate is where the Taylor remainder and the
discarded conjugate derivatives enter. -/
theorem compare_frozen {x : I → T} {a b : ℝ} (hb' : 0 < b) (ha : a ≤ κ)
    (hx : ∀ i, G.holds b (x i)) (hr : ∀ i, G.holds a (S.model φ χ κ J B W x i)) :
    ∀ i, G.holds a (x i - S.approximation φ χ κ J B i) := by
  obtain ⟨δ,hδ,hd⟩ := S.gap
  have hJ' : φ.mapMatrix J⁻¹ * φ.mapMatrix J = 1 := by
    rw [← map_mul,Matrix.nonsing_inv_mul J hJ,map_one]
  refine G.compare _ _ W (fun i w => S.value φ χ κ (B i w)) (lt_min hb' hδ) hJ' hb.inverse
    ?_ ?_ (fun i => G.weaken (hx i) (min_le_left _ _))
    (fun i => G.weaken (S.approximation_bound h hW hb hd i) (min_le_right _ _))
    (fun i => G.sub (hr i) (G.weaken (S.model_bound h hW hJ hb i) ha))
  · intro i w hw
    refine S.value_bound hb (hb.coefficient i w hw) (fun a ha _ => ?_)
    exact le_of_not_gt fun hh => (S.nonneg (S.mem_below.mp ha).1).not_gt (head_lt_head.mp hh)
  · intro i j hw
    have hp := S.increment_of_zero (h.supports i [j]) (h.linear i j)
    exact G.weaken (S.value_positive hb hd hp.2 (hb.coefficient i [j] hw)) (min_le_right _ _)
end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Frozen
section -- module Hilbert16.Implicit.Loss
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Implicit
variable {ι : Type} {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
public def Rate (l : Filter ι) (U : ι → ℝ) (a : ℝ) (f : ι → E) : Prop :=
  ∀ d : ℝ, d < a → ∀ᶠ i in l, ‖f i‖ ≤ Real.exp (-d*U i)
variable {l : Filter ι} {U : ι → ℝ} {a b : ℝ} {f g : ι → E}
namespace Rate
theorem of_estimate {f : ι → ℂ} (hf : Expansion.Estimate l U f a) (hU : Tendsto U l atTop) :
    Rate l U a f := fun _ hd => hf.absorb hU hd
theorem of_subexponential {f : ι → ℂ} (hf : Expansion.Subexponential l U f)
    (hU : Tendsto U l atTop) : Rate l U 0 f :=
  fun d hd => (hf (-d/2) (by linarith)).absorb hU (by linarith)
theorem decays {f : ι → ℂ} (hf : Rate l U a f) (ha : 0 < a) :
    Expansion.Decays l U f := by
  refine ⟨a/2,half_pos ha,0,?_⟩
  simpa only [zero_sub,neg_mul] using hf _ (half_lt_self ha)
theorem weaken (h : Rate l U a f) (hb : b ≤ a) : Rate l U b f :=
  fun _ hd => h _ (hd.trans_le hb)
theorem of_le {g : ι → F} (h : Rate l U a f) (he : ∀ᶠ i in l, ‖g i‖ ≤ ‖f i‖) :
    Rate l U a g := fun _ hd => (he.and (h _ hd)).mono fun _ hi => hi.1.trans hi.2
theorem congr (h : Rate l U a f) (he : f =ᶠ[l] g) : Rate l U a g :=
  h.of_le (he.mono fun _ hi => by rw [hi])
theorem neg (h : Rate l U a f) : Rate l U a (fun i => - f i) :=
  h.of_le (Eventually.of_forall fun _ => (norm_neg _).le)
theorem zero (he : ∀ᶠ i in l, f i = 0) : Rate l U a f :=
  fun _ _ => he.mono fun _ hi => by rw [hi,norm_zero]; positivity
theorem bounded (hU : Tendsto U l atTop) {B : ℝ} (hf : ∀ᶠ i in l, ‖f i‖ ≤ B) :
    Rate l U 0 f := by
  intro d hd
  have he := Real.tendsto_exp_atTop.comp (hU.const_mul_atTop (neg_pos.mpr hd))
  exact (hf.and (he.eventually (eventually_ge_atTop B))).mono fun _ h => h.1.trans h.2
theorem const (hU : Tendsto U l atTop) (x : E) : Rate l U 0 (fun _ => x) :=
  bounded hU (B := ‖x‖) (Eventually.of_forall fun _ => le_rfl)
theorem add (h : Rate l U a f) (k : Rate l U a g) (hU : Tendsto U l atTop) :
    Rate l U a (fun i => f i + g i) := by
  intro d hd
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  have he := Real.tendsto_exp_atTop.comp (hU.const_mul_atTop (sub_pos.mpr hc))
  filter_upwards [h c hc',k c hc',he.eventually (eventually_ge_atTop 2)] with i hi hj hu
  calc
    _ ≤ 2 * Real.exp (-c*U i) := by linarith [norm_add_le (f i) (g i)]
    _ ≤ Real.exp ((c-d)*U i) * Real.exp (-c*U i) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
theorem product {g : ι → F} {v : ι → G} (h : Rate l U a f) (k : Rate l U b g)
    (he : ∀ᶠ i in l, ‖v i‖ ≤ ‖f i‖ * ‖g i‖) : Rate l U (a+b) v := by
  intro d hd
  let c := (a-b+d)/2
  filter_upwards [he,h c (by unfold c; linarith),k (d-c) (by unfold c; linarith)] with i hi hf hg
  apply (hi.trans (mul_le_mul hf hg (norm_nonneg _) (by positivity))).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring
theorem apply [NormedSpace ℝ E] [NormedSpace ℝ F] {A : ι → E →L[ℝ] F}
    (h : Rate l U a A) (k : Rate l U b f) : Rate l U (a+b) (fun i => A i (f i)) :=
  h.product k (Eventually.of_forall fun i => (A i).le_opNorm _)
theorem linear [NormedSpace ℝ E] [NormedSpace ℝ F] (h : Rate l U a f)
    (hU : Tendsto U l atTop) (A : E →L[ℝ] F) : Rate l U a (fun i => A (f i)) := by
  simpa only [zero_add] using (const hU A).apply h
end Rate
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Loss
section -- module Hilbert16.Implicit.Compare
noncomputable section
open Filter Function Topology
namespace Hilbert16.Implicit
variable {ι : Type} {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
/-- Both quantities have subexponential growth. Their difference
decays at every rate smaller than a. -/
public structure Compared (l : Filter ι) (U : ι → ℝ) (a : ℝ) (f g : ι → E) : Prop where
  left : Rate l U 0 f
  right : Rate l U 0 g
  diff : Rate l U a (fun i => f i - g i)
namespace Compared
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {f g h k : ι → E}
theorem same (hf : Rate l U 0 f) : Compared l U a f f :=
  ⟨hf,hf,Rate.zero (Eventually.of_forall fun _ => sub_self _)⟩
theorem const (hU : Tendsto U l atTop) (c : E) : Compared l U a (fun _ => c) (fun _ => c) :=
  same (Rate.const hU c)
theorem of_zero (ha : 0 ≤ a) (hf : Rate l U a f) : Compared l U a f (fun _ => 0) :=
  ⟨hf.weaken ha,Rate.zero (Eventually.of_forall fun _ => rfl),by simpa only [sub_zero] using hf⟩
theorem congr (hf : Compared l U a f g) (hh : f =ᶠ[l] h) (hk : g =ᶠ[l] k) :
    Compared l U a h k :=
  ⟨hf.left.congr hh,hf.right.congr hk,hf.diff.congr (hh.sub hk)⟩
theorem add (hf : Compared l U a f g) (hh : Compared l U a h k) (hU : Tendsto U l atTop) :
    Compared l U a (fun i => f i + h i) (fun i => g i + k i) := by
  refine ⟨hf.left.add hh.left hU,hf.right.add hh.right hU,?_⟩
  exact (hf.diff.add hh.diff hU).congr (Eventually.of_forall fun i => by dsimp; abel)
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
theorem linear (hf : Compared l U a f g) (hU : Tendsto U l atTop) (L : E →L[ℝ] F) :
    Compared l U a (L ∘ f) (L ∘ g) :=
  ⟨hf.left.linear hU L,hf.right.linear hU L,
    (hf.diff.linear hU L).congr (Eventually.of_forall fun _ => L.map_sub _ _)⟩
theorem apply {A B : ι → E →L[ℝ] F} (hA : Compared l U a A B) (hf : Compared l U a f g)
    (hU : Tendsto U l atTop) :
    Compared l U a (fun i => A i (f i)) (fun i => B i (g i)) := by
  have h₁ := hA.diff.apply hf.left
  have h₂ := hA.right.apply hf.diff
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  refine ⟨by simpa only [add_zero] using hA.left.apply hf.left,
    by simpa only [add_zero] using hA.right.apply hf.right,?_⟩
  exact (h₁.add h₂ hU).congr (Eventually.of_forall fun i => by simp)
theorem bilin {v w : ι → F} (hf : Compared l U a f g) (hv : Compared l U a v w)
    (hU : Tendsto U l atTop) (L : E →L[ℝ] F →L[ℝ] G) :
    Compared l U a (fun i => L (f i) (v i)) (fun i => L (g i) (w i)) :=
  (hf.linear hU L).apply hv hU
end Compared
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Compare
section -- module Hilbert16.Implicit.Jets
noncomputable section
open Filter Function Topology
namespace Hilbert16.Implicit
variable {ι : Type}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public def NearDiff (l : Filter ι) (x : ι → X) (f : X → E) : Prop :=
  ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), DifferentiableAt ℝ f z
public def NearEq (l : Filter ι) (x : ι → X) (f g : X → E) : Prop :=
  ∀ᶠ i in l, f =ᶠ[𝓝 (x i)] g
public def Jets (l : Filter ι) (U : ι → ℝ) (a : ℝ) (x y : ι → X) (n : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : X → Y) : Prop :=
  match n with
  | 0 => Compared l U a (f ∘ x) (g ∘ y)
  | k+1 => Compared l U a (f ∘ x) (g ∘ y) ∧ NearDiff l x f ∧ NearDiff l y g ∧
      Jets l U a x y k (fderiv ℝ f) (fderiv ℝ g)
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → X} {k : ℕ}
  {f g h j : X → E} {u v : X → F}
omit [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem NearEq.symm (h : NearEq l x f g) : NearEq l x g f := h.mono fun _ hi => hi.symm
theorem NearEq.deriv (h : NearEq l x f g) : NearEq l x (fderiv ℝ f) (fderiv ℝ g) := by
  filter_upwards [h] with i hi
  filter_upwards [eventually_eventually_nhds.mpr hi] with z hz
  exact Filter.EventuallyEq.fderiv_eq hz
theorem NearDiff.congr (h : NearDiff l x f) (he : NearEq l x f g) : NearDiff l x g := by
  filter_upwards [h,he] with i hi he
  filter_upwards [hi,eventually_eventually_nhds.mpr he] with z hz he
  exact hz.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)
theorem NearDiff.has {df : X → X →L[ℝ] E}
    (h : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z) :
    NearDiff l x f ∧ NearEq l x df (fderiv ℝ f) :=
  ⟨h.mono fun _ hi => hi.mono fun _ hz => hz.differentiableAt,
    h.mono fun _ hi => hi.mono fun _ hz => hz.fderiv.symm⟩
namespace Jets
theorem value (h : Jets l U a x y k f g) : Compared l U a (f ∘ x) (g ∘ y) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1
theorem lower (h : Jets l U a x y (k+1) f g) : Jets l U a x y k f g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩
theorem congr (hf : Jets l U a x y k f g) (he : NearEq l x f h) (he' : NearEq l y g j) :
    Jets l U a x y k h j := by
  induction k generalizing E with
  | zero =>
    exact hf.value.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds)
  | succ k ih =>
    exact ⟨hf.1.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds),
      hf.2.1.congr he,hf.2.2.1.congr he',ih hf.2.2.2 he.deriv he'.deriv⟩
theorem construct {df dg : X → X →L[ℝ] E} (h : Compared l U a (f ∘ x) (g ∘ y))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt g (dg z) z)
    (hd : Jets l U a x y k df dg) : Jets l U a x y (k+1) f g :=
  ⟨h,(NearDiff.has hf).1,(NearDiff.has hg).1,hd.congr (NearDiff.has hf).2 (NearDiff.has hg).2⟩
theorem const (hU : Tendsto U l atTop) (c : E) : Jets l U a x y k (fun _ => c) (fun _ => c) := by
  induction k generalizing E with
  | zero => exact Compared.const hU c
  | succ k ih =>
    exact construct (Compared.const hU c)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (ih 0)
theorem add (hf : Jets l U a x y k f g) (hh : Jets l U a x y k h j) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => f z + h z) (fun z => g z + j z) := by
  induction k generalizing E with
  | zero => exact hf.value.add hh.value hU
  | succ k ih =>
    refine construct (hf.1.add hh.1 hU) ?_ ?_ (ih hf.2.2.2 hh.2.2.2)
    · filter_upwards [hf.2.1, hh.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
    · filter_upwards [hf.2.2.1, hh.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
theorem linear (hf : Jets l U a x y k f g) (hU : Tendsto U l atTop) (L : E →L[ℝ] F) :
    Jets l U a x y k (fun z => L (f z)) (fun z => L (g z)) := by
  induction k generalizing E F with
  | zero => exact hf.value.linear hU L
  | succ k ih =>
    refine construct (hf.1.linear hU L) ?_ ?_ (ih hf.2.2.2 (ContinuousLinearMap.compL ℝ X E F L))
    · exact hf.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
    · exact hf.2.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
end Jets
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Jets
section -- module Hilbert16.Flags.JetGrade
noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags
open Implicit
variable {ι : Type} {X E F H : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def JetRate (l : Filter ι) (U : ι → ℝ) (x : ι → X) (ε : ℝ) (k : ℕ) (a : ℝ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) : Prop :=
  match k with
  | 0 => Rate l U a (f ∘ x)
  | k+1 => Rate l U a (f ∘ x) ∧ NearDiff l x f ∧ JetRate l U x ε k (a-ε) (fderiv ℝ f)
namespace JetRate
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} {ε a b : ℝ} {k : ℕ}
  {f g : X → E} {v : X → F}
theorem value (h : JetRate l U x ε k a f) : Rate l U a (f ∘ x) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1
theorem lower (h : JetRate l U x ε (k+1) a f) : JetRate l U x ε k a f := by
  induction k generalizing a E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,ih h.2.2⟩
theorem weaken (h : JetRate l U x ε k a f) (hb : b ≤ a) : JetRate l U x ε k b f := by
  induction k generalizing a b E with
  | zero => exact h.value.weaken hb
  | succ k ih => exact ⟨h.1.weaken hb,h.2.1,ih h.2.2 (sub_le_sub_right hb _)⟩
theorem charge (h : JetRate l U x 0 k a f) (hε : 0 ≤ ε) : JetRate l U x ε k a f := by
  induction k generalizing a E with
  | zero => exact h
  | succ k ih => exact ⟨h.1,h.2.1,(ih h.2.2).weaken (by linarith)⟩
theorem improve (h : JetRate l U x 0 k 0 f) (hv : Rate l U a (f ∘ x)) (hε : 0 ≤ ε) :
    JetRate l U x ε k (min a ε) f := by
  cases k with
  | zero => exact hv.weaken (min_le_left _ _)
  | succ k =>
    exact ⟨hv.weaken (min_le_left _ _),h.2.1,
      (h.2.2.charge hε).weaken (by linarith [min_le_right a ε])⟩
theorem discharge_aux (N : ℕ) (h : ∀ ε > 0, JetRate l U x ε k (a - N*ε) f) :
    JetRate l U x 0 k a f := by
  induction k generalizing N E with
  | zero =>
    intro d hd
    have hp : 0 < (N:ℝ)+1 := by positivity
    let ε := (a - d) / (N+1)
    have he : 0 < ε := div_pos (sub_pos.mpr hd) hp
    have he' : ε * (N+1) = a-d := div_mul_cancel₀ _ hp.ne'
    exact h ε he d (by linarith)
  | succ k ih =>
    refine ⟨(ih N (fun ε he => (h ε he).lower)).value,(h 1 one_pos).2.1,?_⟩
    rw [sub_zero]
    apply ih (N+1)
    intro ε he
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,sub_sub] using (h ε he).2.2
theorem discharge (h : ∀ ε > 0, JetRate l U x ε k a f) : JetRate l U x 0 k a f :=
  discharge_aux 0 (by simpa using h)
theorem congr (hf : JetRate l U x ε k a f) (he : NearEq l x f g) :
    JetRate l U x ε k a g := by
  induction k generalizing E a with
  | zero => exact hf.value.congr (he.mono fun _ hi => hi.eq_of_nhds)
  | succ k ih =>
    exact ⟨hf.1.congr (he.mono fun _ hi => hi.eq_of_nhds),hf.2.1.congr he,ih hf.2.2 he.deriv⟩
theorem construct {df : X → X →L[ℝ] E} (hv : Rate l U a (f ∘ x))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z)
    (hd : JetRate l U x ε k (a-ε) df) : JetRate l U x ε (k+1) a f :=
  ⟨hv,(NearDiff.has hf).1,hd.congr (NearDiff.has hf).2⟩
theorem zero : JetRate l U x ε k a (fun _ => (0 : E)) := by
  induction k generalizing E a with
  | zero => exact Rate.zero (Eventually.of_forall fun _ => rfl)
  | succ k ih =>
    exact construct (Rate.zero (Eventually.of_forall fun _ => rfl))
      (Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const 0 z) ih
theorem const (hU : Tendsto U l atTop) (c : E) : JetRate l U x ε k 0 (fun _ => c) := by
  cases k with
  | zero => exact Rate.const hU c
  | succ k =>
    exact construct (Rate.const hU c)
      (Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const c z) zero
theorem add (hf : JetRate l U x ε k a f) (hg : JetRate l U x ε k a g)
    (hU : Tendsto U l atTop) : JetRate l U x ε k a (fun z => f z + g z) := by
  induction k generalizing E a with
  | zero => exact hf.value.add hg.value hU
  | succ k ih =>
    refine construct (hf.1.add hg.1 hU) ?_ (ih hf.2.2 hg.2.2)
    filter_upwards [hf.2.1,hg.2.1] with i h₁ h₂
    filter_upwards [h₁,h₂] with z hz hw
    exact hz.hasFDerivAt.add hw.hasFDerivAt
theorem linear (hf : JetRate l U x ε k a f) (hU : Tendsto U l atTop) (L : E →L[ℝ] F) :
    JetRate l U x ε k a (fun z => L (f z)) := by
  induction k generalizing E F a with
  | zero => exact hf.value.linear hU L
  | succ k ih =>
    refine construct (hf.1.linear hU L) ?_ (ih hf.2.2 (ContinuousLinearMap.compL ℝ X E F L))
    exact hf.2.1.mono fun _ hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
theorem neg (hf : JetRate l U x ε k a f) (hU : Tendsto U l atTop) :
    JetRate l U x ε k a (fun z => -f z) :=
  hf.linear hU (-ContinuousLinearMap.id ℝ E)
theorem bilin (hf : JetRate l U x ε k a f) (hv : JetRate l U x ε k b v)
    (hU : Tendsto U l atTop) (L : E →L[ℝ] F →L[ℝ] H) :
    JetRate l U x ε k (a+b) (fun z => L (f z) (v z)) := by
  induction k generalizing E F H a b with
  | zero => exact (hf.value.linear hU L).apply hv.value
  | succ k ih =>
    have h₁ := ih (hf.lower.linear hU L) hv.2.2 (ContinuousLinearMap.compL ℝ X F H)
    have h₂ := ih (hv.lower.linear hU L.flip) hf.2.2 (ContinuousLinearMap.compL ℝ X E H)
    rw [← add_sub_assoc] at h₁
    rw [← add_sub_assoc,add_comm b] at h₂
    refine construct ((hf.1.linear hU L).apply hv.1) ?_ (h₁.add h₂ hU)
    filter_upwards [hf.2.1,hv.2.1] with i h₁ h₂
    filter_upwards [h₁,h₂] with z hz hw
    exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
public def grade (l : Filter ι) (U : ι → ℝ) (hU : Tendsto U l atTop) (x : ι → X) (ε : ℝ) (k : ℕ) :
    Grade (X → ℂ) where
  holds a f := JetRate l U x ε k a f
  weaken := weaken
  zero _ := zero
  one := const hU 1
  add h₁ h₂ := add h₁ h₂ hU
  neg h := neg h hU
  mul h₁ h₂ := bilin h₁ h₂ hU (ContinuousLinearMap.mul ℝ ℂ)
end JetRate
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.JetGrade
section -- module Hilbert16.Flags.FrozenScale
noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.JetRate
open Implicit Exponent
variable {ι : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k : ℕ} {a ε : ℝ}
theorem exp {f : X → ℂ} (hU : Tendsto U l atTop) (hf : JetRate l U x 0 k 0 f)
    (hv : Rate l U a (fun i => Complex.exp (f (x i)))) :
    JetRate l U x 0 k a (fun z => Complex.exp (f z)) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have h₁ := ih hf.lower
    have h₂ := h₁.bilin hf.2.2 hU (ContinuousLinearMap.lsmul ℝ ℂ)
    rw [sub_zero,add_zero] at h₂
    apply construct hv (df := fun z => Complex.exp (f z) • fderiv ℝ f z)
    · exact hf.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.cexp
    · rw [sub_zero]
      exact h₂
public def character (Z : X → ℂ) : Multiplicative (Exponent 1) →* (X → ℂ) where
  toFun a z := Complex.exp (-(head a.toAdd : ℂ) * Z z)
  map_one' := by ext z; simp
  map_mul' a b := by
    ext z
    change Complex.exp (-(head (a.toAdd+b.toAdd) : ℂ) * Z z) = _
    simp [add_mul,Complex.exp_add]
    exact mul_comm _ _
theorem character_bound (hU : Tendsto U l atTop) {Z : X → ℂ}
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i) (e : Exponent 1) :
    JetRate l U x 0 k (head e) (character Z (.ofAdd e)) := by
  let c := -(head e : ℂ)
  have hf : JetRate l U x 0 k 0 (fun z => c * Z z) :=
    hz.linear hU (ContinuousLinearMap.mul ℝ ℂ c)
  apply exp hU hf
  intro d hd
  filter_upwards [he,hU.eventually (eventually_ge_atTop 0)] with i hi hpos
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [c,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,hi]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hd.le) hpos
public def tubes (l : Filter ι) (x : ι → X) : Filter X := l.bind fun i => 𝓝 (x i)
public abbrev BandGerm (l : Filter ι) (x : ι → X) := Germ (tubes l x) ℂ
public def toBand (l : Filter ι) (x : ι → X) : (X → ℂ) →+* BandGerm l x :=
  Germ.coeRingHom (tubes l x)
omit [NormedSpace ℝ X] in
theorem toBand_eq {f g : X → ℂ} : toBand l x f = toBand l x g ↔ NearEq l x f g :=
  Germ.coe_eq.trans eventually_bind
public def bandGrade (hU : Tendsto U l atTop) (x : ι → X) (ε : ℝ) (k : ℕ) : Grade (BandGerm l x) where
  holds a g := ∃ f, toBand l x f = g ∧ JetRate l U x ε k a f
  weaken := by rintro a b g ⟨f,rfl,hf⟩ hb; exact ⟨f,rfl,hf.weaken hb⟩
  zero a := ⟨0,map_zero _,zero⟩
  one := ⟨1,map_one _,const hU 1⟩
  add := by
    rintro a _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,map_add _ _ _,hf.add hg hU⟩
  neg := by
    rintro a _ ⟨f,rfl,hf⟩
    exact ⟨-f,map_neg _ _,hf.neg hU⟩
  mul := by
    rintro a b _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,map_mul _ _ _,hf.bilin hg hU (ContinuousLinearMap.mul ℝ ℂ)⟩
theorem bandGrade_iff (hU : Tendsto U l atTop) {f : X → ℂ} :
    (bandGrade hU x ε k).holds a (toBand l x f) ↔ JetRate l U x ε k a f := by
  constructor
  · rintro ⟨g,he,hg⟩
    exact hg.congr (toBand_eq.mp he)
  · exact fun h => ⟨f,rfl,h⟩
theorem charge_band (hU : Tendsto U l atTop) {g : BandGerm l x}
    (h : (bandGrade hU x 0 k).holds a g) (he : 0 ≤ ε) :
    (bandGrade hU x ε k).holds a g := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f,rfl,hf.charge he⟩
public def frozen (l : Filter ι) (x : ι → X) (Z : X → ℂ) :
    Multiplicative (Exponent 1) →* BandGerm l x :=
  (toBand l x).toMonoidHom.comp (character Z)
theorem frozen_bound (hU : Tendsto U l atTop) {Z : X → ℂ}
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i) (e : Exponent 1) :
    (bandGrade hU x 0 k).holds (head e) (frozen l x Z (.ofAdd e)) :=
  ⟨_,rfl,character_bound hU hz he e⟩
end Hilbert16.Flags.JetRate
end
end -- module Hilbert16.Flags.FrozenScale
section -- module Hilbert16.Flags.Primitive
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zone (l : Filter ι) : Filter (ι × ℝ) := l ×ˢ 𝓟 (Icc 0 1)
public def sample (x : ι → X) (p : ι × ℝ) := (p.2,x p.1)
public def first : ((ℝ × X) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1,0)
public def second : ((ℝ × X) →L[ℝ] E) →L[ℝ] (X →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ X (ℝ × X) E).flip (ContinuousLinearMap.inr ℝ ℝ X)
public def liftFirst : E →L[ℝ] ((ℝ × X) →L[ℝ] E) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × X) E (ContinuousLinearMap.fst ℝ ℝ X)
public def liftSecond : (X →L[ℝ] E) →L[ℝ] ((ℝ × X) →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ (ℝ × X) X E).flip (ContinuousLinearMap.snd ℝ ℝ X)
theorem split (A : (ℝ × X) →L[ℝ] E) : liftFirst (first A) + liftSecond (second A) = A := by
  apply ContinuousLinearMap.ext
  rintro ⟨t,v⟩
  change t • A (1,0) + A (0,v) = A (t,v)
  rw [← map_smul,← map_add]
  simp
public def dt (f : ℝ × X → E) := first ∘ fderiv ℝ f
public def dx (f : ℝ × X → E) := second ∘ fderiv ℝ f
public def cut (t : ℝ) (f : ℝ × X → E) (z : X) := f (t,z)
variable {f g : ℝ × X → E} {y : ℝ × X}
theorem hasDerivAt (h : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t => f (t,y.2)) (dt f y) y.1 :=
  (h.hasFDerivAt.comp y.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2)).hasDerivAt
theorem hasFDerivAt (h : DifferentiableAt ℝ f y) :
    HasFDerivAt (cut y.1 f) (dx f y) y.2 :=
  h.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right _ _)
theorem commute (h : ContDiffAt ℝ 2 f y) : dt (dx f) y = dx (dt f) y := by
  have h₁ : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have h₂ := (second.hasFDerivAt.comp y h₁.hasFDerivAt).fderiv
  have h₃ := (first.hasFDerivAt.comp y h₁.hasFDerivAt).fderiv
  change first (fderiv ℝ (second ∘ fderiv ℝ f) y) =
    second (fderiv ℝ (first ∘ fderiv ℝ f) y)
  rw [h₂,h₃]
  exact ContinuousLinearMap.ext fun v => he (1,0) (0,v)
variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k : ℕ} {a : ℝ} {t : ℝ}
theorem tendsto_section (ht : t ∈ Icc 0 1) : Tendsto (fun i => (i,t)) l (zone l) :=
  tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => ht))
public def Smooth (l : Filter ι) (x : ι → X) (k : ℕ) (f : ℝ × X → E) :=
  ∀ᶠ i in zone l, ContDiffAt ℝ (k:ℕ) f (sample x i)
public def Bounds (l : Filter ι) (U : ι → ℝ) (x : ι → X) (k : ℕ) (a : ℝ) (f : ℝ × X → E) :=
  JetRate (zone l) (U ∘ Prod.fst) (sample x) 0 k a f
theorem Smooth.near (h : Smooth l x (k+1) f) : NearDiff (zone l) (sample x) f := by
  filter_upwards [h] with i hi
  exact (hi.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)
theorem Smooth.differentiate (h : Smooth l x (k+1) f) : Smooth l x k (dx f) := by
  filter_upwards [h] with i hi
  exact second.contDiff.contDiffAt.comp _ (hi.fderiv_right (m := k) (by simp))
theorem Smooth.commute (h : Smooth l x (k+1+1) f) :
    NearEq (zone l) (sample x) (dt (dx f)) (dx (dt f)) := by
  filter_upwards [h] with i hi
  filter_upwards [hi.eventually (by simp)] with z hz
  exact TrialSegment.commute (hz.of_le (by exact_mod_cast (show 2 ≤ k+1+1 by omega)))
theorem near_cut (ht : t ∈ Icc 0 1) (h : NearDiff (zone l) (sample x) f) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (cut t f) (cut t (dx f) z) z := by
  filter_upwards [(tendsto_section ht).eventually h] with i hi
  have ht' : Tendsto (fun z : X => (t,z)) (𝓝 (x i)) (𝓝 (sample x (i,t))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht'.eventually hi).mono fun z hz => hasFDerivAt hz
theorem Bounds.restrict (h : Bounds l U x k a f) (hU : Tendsto U l atTop) (ht : t ∈ Icc 0 1) :
    JetRate l U x 0 k a (cut t f) := by
  have hv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : ℝ} {f : ℝ × X → Y}
      (h : Rate (zone l) (U ∘ Prod.fst) b (f ∘ sample x)) : Rate l U b (cut t f ∘ x) :=
    fun d hd => (tendsto_section ht).eventually (h d hd)
  induction k generalizing E a with
  | zero => exact hv h
  | succ k ih =>
    exact JetRate.construct (hv h.1) (near_cut ht h.2.1)
      (ih (h.2.2.linear (hU.comp tendsto_fst) second))
theorem value_primitive (hf : NearDiff (zone l) (sample x) f)
    (h₀ : NearEq l x (cut 0 f) 0)
    (h : Rate (zone l) (U ∘ Prod.fst) a (dt f ∘ sample x)) :
    Rate (zone l) (U ∘ Prod.fst) a (f ∘ sample x) := by
  intro d hd
  apply eventually_prod_principal_iff.mpr
  filter_upwards [eventually_prod_principal_iff.mp hf,h₀,eventually_prod_principal_iff.mp (h d hd)]
    with i hi h₀ hb
  intro t ht
  have he : f (0,x i) = 0 := h₀.eq_of_nhds
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => f (s,x i))
    (f' := fun s => dt f (s,x i)) (C := Real.exp (-d*U i))
    (fun s hs => (hasDerivAt ((hi s hs).self_of_nhds)).hasDerivWithinAt)
    (fun s hs => hb s (Ico_subset_Icc_self hs)) t ht
  rw [he,sub_zero,sub_zero] at hm
  exact hm.trans (mul_le_of_le_one_right (Real.exp_nonneg _) ht.2)
theorem primitive (hU : Tendsto U l atTop) (hf : Smooth l x (k+1) f)
    (h₀ : NearEq l x (cut 0 f) 0) (h : Bounds l U x k a (dt f)) :
    Bounds l U x k a f := by
  have hu : Tendsto (U ∘ Prod.fst) (zone l) atTop := hU.comp tendsto_fst
  induction k generalizing E with
  | zero => exact value_primitive hf.near h₀ h
  | succ k ih =>
    have hz : NearEq l x (cut 0 (dx f)) 0 := by
      filter_upwards [near_cut ⟨le_rfl,zero_le_one⟩ hf.near,h₀.deriv] with i hi he
      filter_upwards [hi,he] with z hz h
      simpa [hz.fderiv] using h
    have hd : Bounds l U x k a (dt (dx f)) := by
      have H := h.2.2.linear hu second
      rw [sub_zero] at H
      exact H.congr hf.commute.symm
    have hx := ih hf.differentiate hz hd
    have hh := ((JetRate.lower h).linear hu liftFirst).add (JetRate.linear hx hu liftSecond) hu
    refine ⟨value_primitive hf.near h₀ h.1,hf.near,?_⟩
    rw [sub_zero]
    exact hh.congr (Eventually.of_forall fun _ => Eventually.of_forall fun z => split (fderiv ℝ f z))
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.Primitive
section -- module Hilbert16.Flags.TaylorSegment
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k : ℕ} {a : ℝ}
public def divided (m : ℕ) (t : ℝ) := t^m / m.factorial
theorem divided_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (divided (m+1)) (divided m t) t := by
  have he : ((m+1:ℕ) : ℝ) * t^m / (m+1).factorial = divided m t := by
    rw [Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]
    rfl
  have ht := ((hasDerivAt_id t).pow (m+1)).div_const ((m+1).factorial : ℝ)
  simp only [Pi.pow_apply,id_eq,Nat.add_sub_cancel,mul_one,he] at ht
  exact ht
variable (H : ℕ → ℝ × X → E)
public def poly (N : ℕ) (p : ℝ × X) : E :=
  ∑ j ∈ Finset.range N, divided j p.1 • H j (0,p.2)
public def next (n : ℕ) := H (n+1)
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem poly_succ (N : ℕ) (p : ℝ × X) :
    poly H (N+1) p = poly H N p + divided N p.1 • H N (0,p.2) :=
  Finset.sum_range_succ _ _
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem poly_zero (N : ℕ) (z : X) : poly H (N+1) (0,z) = H 0 (0,z) := by
  induction N with
  | zero => simp [poly,divided]
  | succ n ih => rw [poly_succ,ih]; simp [divided]
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem poly_deriv (N : ℕ) (p : ℝ × X) :
    HasDerivAt (fun t => poly H (N+1) (t,p.2)) (poly (next H) N p) p.1 := by
  induction N with
  | zero => simpa [poly,divided] using hasDerivAt_const p.1 (H 0 (0,p.2))
  | succ N ih =>
    have hh := ih.add ((divided_deriv N p.1).smul_const (H (N+1) (0,p.2)))
    simp only [poly_succ H (N+1),poly_succ (next H) N,next]
    exact hh
theorem smooth_poly (N : ℕ) (hH : ∀ j < N, Smooth l x k (H j)) :
    Smooth l x k (poly H N) := by
  induction N with
  | zero =>
    have he : poly H 0 = fun _ => 0 := by funext p; simp [poly]
    rw [he]
    exact Eventually.of_forall fun _ => contDiffAt_const
  | succ N ih =>
    have hh := (tendsto_section (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).eventually
      (hH N (Nat.lt_succ_self N))
    have hzero : ∀ᶠ p in zone l, ContDiffAt ℝ k (H N) (0,x p.1) := tendsto_fst.eventually hh
    have he : poly H (N+1) = fun p => poly H N p + divided N p.1 • H N (0,p.2) :=
      funext (poly_succ H N)
    rw [he]
    filter_upwards [ih (fun j hj => hH j (Nat.lt_succ_of_lt hj)),hzero] with i hi hz
    refine hi.add (((contDiffAt_fst.pow N).div_const _).smul ?_)
    exact hz.comp (sample x i) (f := fun p : ℝ × X => (0,p.2))
      (contDiffAt_const.prodMk contDiffAt_snd)
public def error (N : ℕ) := H 0 - poly H N
theorem taylor_bound (hU : Tendsto U l atTop) (N : ℕ)
    (hs : ∀ j < N, Smooth l x (k+1) (H j))
    (hd : ∀ j < N, NearEq (zone l) (sample x) (dt (H j)) (H (j+1)))
    (hb : Bounds l U x k a (H N)) : Bounds l U x k a (error H N) := by
  induction N generalizing H with
  | zero =>
    have he : error H 0 = H 0 := by funext p; simp [error,poly]
    rwa [he]
  | succ N ih =>
    have h₀ := hs 0 (Nat.zero_lt_succ _)
    have hp := smooth_poly H (N+1) hs
    have he : Smooth l x (k+1) (error H (N+1)) := by
      filter_upwards [h₀,hp] with p h₁ h₂
      exact h₁.sub h₂
    apply primitive hU he
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun z => by
        simp [cut,error,poly_zero]
    · have hn := ih (next H) (fun j hj => hs _ (Nat.succ_lt_succ hj))
        (fun j hj => hd _ (Nat.succ_lt_succ hj)) hb
      apply JetRate.congr hn
      filter_upwards [h₀.near,he.near,hd 0 (Nat.zero_lt_succ _)] with i hf hg hv
      filter_upwards [hf,hg,hv] with p hf hg hv
      have hu := ((hasDerivAt hf).sub (poly_deriv H N p)).unique (hasDerivAt hg)
      rw [hv] at hu
      exact hu
theorem taylor_endpoint (hU : Tendsto U l atTop) (N : ℕ)
    (hs : ∀ j < N, Smooth l x (k+1) (H j))
    (hd : ∀ j < N, NearEq (zone l) (sample x) (dt (H j)) (H (j+1)))
    (hb : Bounds l U x k a (H N)) :
    JetRate l U x 0 k a (cut 1 (H 0) - cut 1 (poly H N)) :=
  (taylor_bound H hU N hs hd hb).restrict hU ⟨zero_le_one,le_rfl⟩
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.TaylorSegment
section -- module Hilbert16.Flags.TaylorWords
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
theorem Grade.word_bound {I T : Type} [CommRing T] (G : Grade T) {a : ℝ} {x : I → T}
    (hx : ∀ i, G.holds a (x i)) (w : List I) :
    G.holds (w.length*a) (w.map x).prod := by
  induction w with
  | nil => simpa using G.one
  | cons i w ih => simpa [add_mul,add_comm] using G.mul (hx i) ih
namespace TrialSegment
open Implicit
variable {I : Type} [Fintype I] [DecidableEq I]
public def level (I : Type) [Fintype I] [DecidableEq I] : ℕ → Finset (List I)
  | 0 => {[]}
  | n+1 => ((level I n) ×ˢ Finset.univ).image (fun p => p.2 :: p.1)
@[simp] theorem mem_level {n : ℕ} {w : List I} : w ∈ level I n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [level]
  | succ n ih =>
    constructor
    · intro hw
      obtain ⟨⟨v,i⟩,hp,rfl⟩ := Finset.mem_image.mp hw
      simp [ih.mp (Finset.mem_product.mp hp).1]
    · cases w with
      | nil => simp
      | cons i w =>
        intro h
        exact Finset.mem_image.mpr ⟨(w,i),Finset.mem_product.mpr
          ⟨ih.mpr (by simpa using h),Finset.mem_univ _⟩,rfl⟩
theorem sum_level_succ {A : Type} [AddCommMonoid A] (f : List I → A) (n : ℕ) :
    ∑ w ∈ level I (n+1), f w = ∑ w ∈ level I n, ∑ i, f (i :: w) := by
  rw [level,Finset.sum_image,Finset.sum_product]
  · rintro ⟨v,i⟩ _ ⟨w,j⟩ _ he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    rfl
public def short (I : Type) [Fintype I] [DecidableEq I] (N : ℕ) : Finset (List I) :=
  (Finset.range N).biUnion (level I)
@[simp] theorem mem_short {N : ℕ} {w : List I} : w ∈ short I N ↔ w.length < N := by
  simp [short,Finset.mem_biUnion]
theorem sum_short {A : Type} [AddCommMonoid A] (f : List I → A) (N : ℕ) :
    ∑ w ∈ short I N, f w = ∑ j ∈ Finset.range N, ∑ w ∈ level I j, f w := by
  refine Finset.sum_biUnion ?_
  intro j _ k _ h
  exact Finset.disjoint_left.mpr fun w hj hk => h ((mem_level.mp hj).symm.trans (mem_level.mp hk))
variable {ι : Type} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k : ℕ} {a : ℝ} {f : X → E}
public def constantAlong (f : X → E) : ℝ × X → E := f ∘ Prod.snd
theorem constantAlong_bound (hU : Tendsto U l atTop) (hf : JetRate l U x 0 k a f) :
    Bounds l U x k a (constantAlong f) := by
  have hv {Y : Type} [NormedAddCommGroup Y] {b : ℝ} {f : X → Y}
      (h : Rate l U b (f ∘ x)) : Rate (zone l) (U ∘ Prod.fst) b (constantAlong f ∘ sample x) :=
    fun d hd => tendsto_fst.eventually (h d hd)
  induction k generalizing E a with
  | zero => exact hv hf
  | succ k ih =>
    have h := JetRate.linear (ih hf.2.2) (hU.comp tendsto_fst) liftSecond
    refine JetRate.construct (hv hf.1) ?_ h
    filter_upwards [tendsto_fst.eventually hf.2.1] with p hp
    filter_upwards [continuous_snd.tendsto (sample x p) |>.eventually hp] with z hz
    exact hz.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt
theorem Smooth.product {b c : ℝ × X → ℂ} (hb : Smooth l x k b) (hc : Smooth l x k c) :
    Smooth l x k (b*c) := by
  filter_upwards [hb,hc] with _ h₁ h₂
  exact h₁.mul h₂
theorem Smooth.sum {α : Type} {s : Finset α} {g : α → ℝ × X → E}
    (hg : ∀ i ∈ s, Smooth l x k (g i)) : Smooth l x k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Eventually.of_forall fun _ => contDiffAt_const
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [hg i (Finset.mem_insert_self _ _),
      ih (fun _ h => hg _ (Finset.mem_insert_of_mem h))] with p h₁ h₂
    exact h₁.add h₂
omit [Fintype I] [DecidableEq I] in
theorem Smooth.word {D : I → ℝ × X → ℂ} (hd : ∀ i, Smooth l x k (D i)) (w : List I) :
    Smooth l x k (w.map D).prod := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => contDiffAt_const
  | cons i w ih => exact (hd i).product ih
end TrialSegment
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.TaylorWords
section -- module Hilbert16.Flags.BandTaylor
noncomputable section
open Filter Function Set Metric Topology
namespace Hilbert16.Flags.Generated
open TrialSegment
variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [DecidableEq I]
  {F : Space E I ℂ → ℂ} {b y : E} (T : WordExpansion b F)
omit [Fintype I] [DecidableEq I] in
theorem prod_word_le {z : I → ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) (w : List I) :
    ‖(w.map z).prod‖ ≤ r^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,norm_mul,pow_succ']
    exact mul_le_mul (hz i) ih (norm_nonneg _) hr
theorem WordExpansion.tail {z : I → ℂ} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hy : y ∈ ball b T.radius) (hz : ∀ i, ‖z i‖ ≤ T.span * r) (N : ℕ) :
    ‖F (y,z) - ∑ w ∈ short I N, T.coeff w y * (w.map z).prod‖ ≤ (∑' w, T.bound w) * r^N := by
  have hs := T.span_pos.le
  have ht : ‖z‖ ≤ T.span := (pi_norm_le_iff_of_nonneg hs).mpr fun i =>
    (hz i).trans (mul_le_of_le_one_right hs hr.2)
  have hh := (T.sums y hy z ht).sub (partial_sum (short I N) (fun w => T.coeff w y * (w.map z).prod))
  refine hh.norm_le_of_bounded (T.summable.hasSum.mul_right _) fun w => ?_
  have hb := T.majorant y hy w
  have hp : 0 ≤ T.bound w := (mul_nonneg (norm_nonneg _) (pow_nonneg hs _)).trans hb
  by_cases hw : w ∈ short I N
  · simpa only [if_pos hw,sub_self,norm_zero] using mul_nonneg hp (pow_nonneg hr.1 N)
  have hn : N ≤ w.length := not_lt.mp (mt mem_short.mpr hw)
  rw [if_neg hw,sub_zero,norm_mul]
  refine (mul_le_mul_of_nonneg_left (prod_word_le (mul_nonneg hs hr.1) hz w) (norm_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul hb (pow_le_pow_of_le_one hr.1 hr.2 hn) (pow_nonneg hr.1 _) hp
public def translated (F : (I → ℂ) → ℂ) (q : Space (I → ℂ) I ℂ) := F (q.1+q.2)
public def divided (F : (I → ℂ) → ℂ) := jetWord (translated F)
omit [DecidableEq I] in
theorem analytic_translated {F : (I → ℂ) → ℂ} {y : I → ℂ} (h : AnalyticAt ℂ F y) :
    AnalyticAt ℂ (translated F) (y,0) :=
  h.comp_of_eq (analyticAt_fst.add analyticAt_snd) (by simp)
theorem analytic_divided {F : (I → ℂ) → ℂ} {J : Set (I → ℂ)} (h : AnalyticOnNhd ℂ F J)
    (w : List I) : AnalyticOnNhd ℂ (divided F w) J :=
  fun _ hx => analytic_jetTuple _ _ (analytic_translated (h _ hx))
variable {X : Type} {l : Filter X} {V : X → ℝ}
theorem absorb_constant (hg : Tendsto V l atTop) {a d C r : ℝ} (hd : d < a) (hr : 0 < r) :
    ∀ᶠ x in l, C * Real.exp (-a * V x) ≤ r * Real.exp (-d * V x) := by
  have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hg.const_mul_atTop (sub_pos.mpr hd)))
  have ht : Tendsto (fun x => C * Real.exp (-((a-d)*V x))) l (𝓝 0) := by
    simpa only [comp_apply,mul_zero] using hh.const_mul C
  filter_upwards [ht.eventually (eventually_le_nhds hr)] with x hx
  have he : -a * V x = -((a-d)*V x) + -d * V x := by ring
  rw [he,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
public def taylor (F : (I → ℂ) → ℂ) (b z : I → ℂ) (N : ℕ) :=
  ∑ w ∈ short I N, divided F w b * (w.map z).prod
theorem taylor_estimate (hg : Tendsto V l atTop) {K : Set (I → ℂ)} (hK : IsCompact K)
    {F : (I → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ F K) {b z : X → I → ℂ}
    (hb : ∀ᶠ x in l, b x ∈ K) {a d : ℝ} (ha : 0 < a)
    (hz : ∀ i, Hilbert16.Expansion.Estimate l V (fun x => z x i) a) {N : ℕ} (hd : d < N * (a/2)) :
    Hilbert16.Expansion.Estimate l V (fun x => F (b x + z x) - taylor F (b x) (z x) N) d := by
  refine ⟨0,eventually_compact hK hb fun m hm y hy ht => ?_⟩
  obtain ⟨T,hT⟩ := exists_jetWords (analytic_translated (hf _ hy))
  have harg : ∀ᶠ x in l, ∀ i, ‖z x i‖ ≤ T.span * Real.exp (-(a/2)*V x) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨C,hC⟩ := hz i
    filter_upwards [hC,absorb_constant (C := Real.exp C) hg (half_lt_self ha) T.span_pos] with x hx he
    rw [sub_eq_add_neg,← neg_mul,Real.exp_add] at hx
    exact hx.trans he
  have hbound := absorb_constant (C := ∑' w, T.bound w) hg hd zero_lt_one
  filter_upwards [ht.eventually (ball_mem_nhds y T.radius_pos),harg.filter_mono hm,hbound.filter_mono hm,
    (hg.eventually_ge_atTop 0).filter_mono hm] with x hx hz hu hv
  have hr : Real.exp (-(a/2)*V x) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv)⟩
  have he := T.tail hr hx hz N
  rw [hT,← Real.exp_nat_mul,show (N:ℝ) * (-(a/2)*V x) = -(N*(a/2))*V x from by ring] at he
  simpa only [translated,taylor,divided,one_mul,zero_sub,neg_mul] using he.trans hu
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.BandTaylor
section -- module Hilbert16.Flags.RowFit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {h : q+1 ≤ n+1} {D E : Tree n Y (q+1)}
public structure Rows (T : L.Moving m A B U p drift) (J : Set Y) (ord : β × ℂ → Y)
    (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) : Prop where
  legal : D.Legal J
  child : ∀ t, T.Fits ord (D.next t) ((Nat.le_succ _).trans h)
  cut : ∀ d ε, ε ∈ Ioc (0:ℝ) 1 →
    Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
      (T.eval ord D.root - T.partialSum ord (top h) (D.support.cut d) D.next) d
theorem Fits.rows (hf : T.Fits ord D h) (hl : D.Legal J) : T.Rows J ord D h :=
  ⟨hl,hf.unroll.2.1,hf.unroll.2.2⟩
theorem Rows.fits (hd : T.Rows J ord D h) (hr : T.RowRegular (top h) (T.eval ord D.root)) :
    T.Fits ord D h := by
  rw [← D.step_eta]
  exact ⟨hr,hd.child,hd.cut⟩
variable [m.NeBot] {ε : ℝ}
theorem Rows.orders (hd : T.Rows J ord D h) (hk : K ⊆ J) (ho : T.OnBand ord K 0) (he : ε ∈ Ioc (0:ℝ) 1) :
    Support.Orders (T.points 0 (T.collar (top h) ε)) (T.re (top h)) D.support
      (T.piece ord (top h) D) := by
  intro t _ a ha
  have hs := T.child_subexp (hq := h) (hd.child t) (hd.legal.unroll.2 t) hk ho he
  have hh : Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
      (Expansion.weight (T.Z (top h)) (-t)) t := Expansion.weight_bound (.of_forall fun _ => le_rfl)
  rw [piece,mul_comm]
  exact hh.mul_subexponential hs ha
theorem Rows.product (hd : T.Rows J ord D h) (he : T.Rows J ord E h)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) : T.Rows J ord (D.product E) h where
  legal := hd.legal.product he.legal
  child t := T.fits_sum _ (J := J) (fun _ _ => (hd.legal.unroll.2 _).product (he.legal.unroll.2 _))
    (fun _ _ => T.fits_product hk ho (hd.legal.unroll.2 _) (he.legal.unroll.2 _) (hd.child _) (he.child _))
  cut d ε hε := by
    rw [product_partial,Tree.product_root]
    exact Support.Transitions.product (fun r => hd.cut r ε hε) (fun r => he.cut r ε hε)
      (hd.orders hk ho hε) (he.orders hk ho hε)
      (((T.re_large _ 0).eventually_ge_atTop 0).filter_mono (T.collar_zone _ 0 hε)) d
theorem Rows.collect {I : Type} {Q : I → Tree n Y (q+1)} {V : Point n Y → ℂ}
    (hc : Tree.Local Q) (hd : ∀ u, T.Rows J ord (Q u) h)
    (he : ∀ d ε, ε ∈ Ioc (0:ℝ) 1 → ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (Q u).root) d) :
    T.Rows J ord (hc.collect V) h where
  legal := hc.legal_collect (fun u => (hd u).legal)
  child t := T.fits_sum _ (fun i _ => (hd i).legal.unroll.2 t) (fun i _ => (hd i).child t)
  cut d ε hh := by
    obtain ⟨s,hs,hb⟩ := he d ε hh
    change Expansion.Estimate _ _ (T.eval ord V - T.partialSum ord _ (hc.parents.cut d) hc.children) d
    rw [T.partialSum_collect s (D := Q) (fun i _ => hc.cut_subset i d)
      (fun i _ => (hd i).legal.unroll.1) (fun t ht => hc.children_root t s
        ((hc.mono_index (Support.mem_cut.mp ht).2).trans hs) (fun i => (hd i).legal.unroll.1 t))]
    have ht := Expansion.Estimate.sum (s := s) (fun i _ => (hd i).cut d ε hh)
    rw [Finset.sum_sub_distrib] at ht
    simpa only [sub_add_sub_cancel] using hb.add ht
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.RowFit
section -- module Hilbert16.Flags.RowIncrement
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer
open Flags
public def Support.origin : Support := ⟨{0},LeftFinite.of_finite (finite_singleton _)⟩
public def Support.erase (S : Support) : Support := ⟨S.set \ {0},S.finite.mono sdiff_subset⟩
theorem Support.cut_erase (S : Support) (d : ℝ) : S.erase.cut d = (S.cut d).erase 0 := by
  ext t
  simp [erase,and_comm,and_assoc]
namespace Tree
variable {n q : ℕ} {Y : Type}
public def lift (D : Tree n Y q) : Tree n Y (q+1) := .step D.root .origin fun t => if t=0 then D else 0
public def increment (D : Tree n Y (q+1)) : Tree n Y (q+1) :=
  .step (D.root - (D.next 0).root) D.support.erase fun t => if t=0 then 0 else D.next t
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
theorem Legal.lift {D : Tree n Y q} (h : D.Legal J) : D.lift.Legal J := by
  refine ⟨fun t ht => if_neg ht,fun t => ?_⟩
  dsimp only
  split <;> first | exact h | exact legal_zero J
theorem Legal.increment {D : Tree n Y (q+1)} (h : D.Legal J) : D.increment.Legal J := by
  refine ⟨fun t ht => ?_,fun t => ?_⟩
  all_goals dsimp only
  · split
    · rfl
    rename_i hn
    exact h.unroll.1 _ (fun he => ht ⟨he,hn⟩)
  split <;> first | exact legal_zero J | exact h.unroll.2 t
end Tree
end Hilbert16.Transfer
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} {ord : β × ℂ → Y} {h : q+1 ≤ n+1} {D : Tree n Y (q+1)}
  {i : Fin (n+1)}
theorem partial_lift (H : Tree n Y q) (d : ℝ) :
    T.partialSum ord i (H.lift.support.cut d) H.lift.next = if 0 ≤ d then T.eval ord H.root else 0 := by
  change T.partialSum ord i (Support.origin.cut d) _ = _
  by_cases hd : 0 ≤ d
  · have he : Support.origin.cut d = {0} := by ext t; simp [Support.origin]; rintro rfl; exact hd
    rw [he,if_pos hd]
    simp [partialSum,Tree.lift,Tree.next,Expansion.weight,funext_iff]
  have he : Support.origin.cut d = ∅ := by ext t; simp [Support.origin]; rintro rfl; exact lt_of_not_ge hd
  simp [partialSum,he,hd]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
theorem partial_increment (hl : D.Legal J) (d : ℝ) :
    T.partialSum ord i (D.increment.support.cut d) D.increment.next =
    T.partialSum ord i (D.support.cut d) D.next -
      T.partialSum ord i ((D.next 0).lift.support.cut d) (D.next 0).lift.next := by
  rw [partial_lift]
  have he : T.partialSum ord i (D.increment.support.cut d) D.increment.next =
      T.partialSum ord i ((D.support.cut d).erase 0) D.next := by
    change T.partialSum _ _ (D.support.erase.cut d) _ = _
    rw [Support.cut_erase]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Tree.increment,Tree.next,if_neg (Finset.mem_erase.mp ht).1]
  rw [he]
  by_cases hd : 0 ∈ D.support.cut d
  · rw [if_pos (Support.mem_cut.mp hd).2,eq_sub_iff_add_eq]
    have hh := Finset.sum_erase_add _ (T.piece ord i D) hd
    have hz : T.piece ord i D 0 = T.eval ord (D.next 0).root := by
      ext x; simp [piece,Expansion.weight]
    rwa [hz] at hh
  rw [Finset.erase_eq_of_notMem hd]
  by_cases ha : 0 ≤ d
  · have hz := hl.unroll.1 0 (fun hx => hd (Support.mem_cut.mpr ⟨hx,ha⟩))
    simp [hz]
  simp [ha]
variable [m.NeBot] {T}
theorem Rows.lift {H : Tree n Y q} (hl : H.Legal J) (hh : T.Fits ord H ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) : T.Rows J ord H.lift h where
  legal := hl.lift
  child t := by
    change T.Fits ord (if t=0 then H else 0) _
    split <;> first | exact hh | exact T.fits_zero _ _
  cut d ε hε := by
    rw [partial_lift]
    change Expansion.Estimate _ _ (T.eval ord H.root - _) _
    split
    · rw [sub_self]; exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
    rename_i hd
    rw [sub_zero]
    exact Expansion.Estimate.of_subexponential (T.child_subexp hh hl hk ho hε) (lt_of_not_ge hd)
theorem Rows.increment (hd : T.Rows J ord D h) (hk : K ⊆ J) (ho : T.OnBand ord K 0) :
    T.Rows J ord D.increment h where
  legal := hd.legal.increment
  child t := by
    change T.Fits ord (if t=0 then 0 else D.next t) _
    split <;> first | exact hd.child _ | exact T.fits_zero _ _
  cut d ε he := by
    rw [partial_increment T hd.legal]
    have hh := (hd.cut d ε he).sub ((Rows.lift (hd.legal.unroll.2 0) (hd.child 0) hk ho).cut d ε he)
    rw [sub_sub_sub_comm] at hh
    exact hh
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.RowIncrement
section -- module Hilbert16.Flags.RowWords
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags TrialSegment
variable {n q : ℕ} {Y I : Type}
public def Clean : {q : ℕ} → Tree n Y q → Prop
  | 0,D => D.values false = D.value
  | _+1,D => 0 ∈ lowerBounds D.support.set ∧ Clean (D.next 0)
variable (D : I → Tree n Y (q+1))
public def gap (a : ℝ) := ∀ i, a ∈ lowerBounds (D i).increment.support.set
theorem exists_gap [Finite I] (hD : ∀ i, (D i).Clean) : ∃ a > 0, gap D a := by
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, gap D a := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨δ,hδ,h⟩ := (D i).support.finite.gap
    filter_upwards [(eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds] with a ha t ht
    exact ha.trans (h t ht.1 (lt_of_le_of_ne ((hD i).1 ht.1) (Ne.symm ht.2)))
  exact (eventually_mem_nhdsWithin.and hh).exists
public def mixed (V : Tree n Y q) : List I → Tree n Y (q+1)
  | [] => V.lift
  | i::w => (D i).increment.product (mixed V w)
theorem mixed_root (V : Tree n Y q) (w : List I) (x : Point n Y) :
    (mixed D V w).root x = V.root x * (w.map (fun i => (D i).increment.root x)).prod := by
  induction w with
  | nil => simp [mixed,lift,root]
  | cons i w ih => simp [mixed,ih,mul_left_comm]
theorem mixed_bound {a : ℝ} (h : gap D a) (V : Tree n Y q) (w : List I) :
    w.length * a ∈ lowerBounds (mixed D V w).support.set := by
  induction w with
  | nil => rintro _ rfl; simp
  | cons i w ih =>
    rintro t ⟨x,hx,y,hy,rfl⟩
    simpa [add_mul,add_comm] using add_le_add (h i hx) (ih hy)
variable (V : List I → Tree n Y q)
public def terms (w : List I) := mixed D (V w) w
theorem terms_short [Fintype I] [DecidableEq I] {a : ℝ} (h : gap D a) (ha : 0 < a)
    {N : ℕ} {d : ℝ} (hd : d < N*a) {w : List I} {s : ℝ} (hs : s ∈ (terms D V w).support.set)
    (he : s ≤ d) : w ∈ short I N := by
  have hu : (w.length:ℝ)*a < N*a := ((mixed_bound D h _ w hs).trans he).trans_lt hd
  exact mem_short.mpr (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hu ha.le))
theorem local_terms [Fintype I] (hD : ∀ i, (D i).Clean) : Local (terms D V) := by
  classical
  obtain ⟨a,ha,h⟩ := exists_gap D hD
  refine ⟨fun d => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (d/a)
  exact (short I N).finite_toSet.subset (by
    rintro w ⟨s,hs,he⟩
    exact terms_short D V h ha ((div_lt_iff₀ ha).mp hN) hs he)
theorem legal_mixed [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {C : Tree n Y q}
    (hd : ∀ i, (D i).Legal J) (hC : C.Legal J) (w : List I) : (mixed D C w).Legal J := by
  induction w with
  | nil => exact hC.lift
  | cons i _ ih => exact (hd i).increment.product ih
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y I : Type} {ord : β × ℂ → Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {h : q+1 ≤ n+1} {D : I → Tree n Y (q+1)}
theorem Rows.mixed {C : Tree n Y q} (hd : ∀ i, T.Rows J ord (D i) h)
    (hC : C.Legal J) (hc : T.Fits ord C ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (w : List I) : T.Rows J ord (Tree.mixed D C w) h := by
  induction w with
  | nil => exact Rows.lift hC hc hk ho
  | cons i _ ih => exact ((hd i).increment hk ho).product ih hk ho
omit [m.NeBot] in
theorem Rows.gap {C : Tree n Y (q+1)} (hd : T.Rows J ord C h)
    {a d ε : ℝ} (ha : a ∈ lowerBounds C.support.set) (hb : d < a) (he : ε ∈ Ioc (0:ℝ) 1) :
    Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h)) (T.eval ord C.root) d := by
  have hz : C.support.cut d = ∅ := by
    ext u
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun h => hb.not_ge ((ha h.1).trans h.2)
  simpa [hz,partialSum] using hd.cut d ε he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.RowWords
section -- module Hilbert16.Flags.RawOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags Generated
variable {n q : ℕ} {Y I : Type} [Fintype I] [DecidableEq I]
public def centers (D : I → Tree n Y (q+1)) (i : I) := (D i).next 0
public def feed (D : I → Tree n Y q) (x : Point n Y) (i : I) := (D i).root x
public def tipFeed : {q : ℕ} → (I → Tree n Y q) → Y → I → ℂ
  | 0,D => fun y i => (D i).value y
  | _+1,D => tipFeed (centers D)
public def operation : {q : ℕ} → (D : I → Tree n Y q) → (∀ i, (D i).Clean) →
    ((I → ℂ) → ℂ) → Tree n Y q
  | 0,D,_,F => .tip (F ∘ tipFeed D)
  | _+1,D,h,F =>
    let H := fun w => operation (centers D) (fun i => (h i).2) (divided F w)
    (local_terms D H h).collect (F ∘ feed D)
variable (D : I → Tree n Y q) (hd : ∀ i, (D i).Clean) (F : (I → ℂ) → ℂ)
omit [Fintype I] [DecidableEq I] in
theorem feed_tip (D : I → Tree n Y 0) (hd : ∀ i,(D i).Clean) (x : Point n Y) : feed D x = tipFeed D x.2 := by
  funext i
  unfold feed tipFeed
  have ht := hd i
  cases he : D i with
  | pair F =>
    rw [he] at ht
    change F (sign x) x.2 = F true x.2
    cases sign x
    · exact congrFun ht _
    rfl
@[simp] theorem operation_root : (operation D hd F).root = F ∘ feed D := by
  cases q with
  | zero => ext x; rw [comp_apply,feed_tip D hd]; rfl
  | succ q => rfl
@[simp] theorem divided_nil : divided F [] = F := by
  ext y
  have he (u : Fin 0 → Space (I → ℂ) I ℂ) :
      iteratedFDeriv ℂ 0 (translated F) (y,0) u / ((0:ℕ).factorial : ℂ) = F y := by
    rw [iteratedFDeriv_zero_apply]
    simp [translated]
  exact he _
theorem sum_singleton {M : Type} (a : M) (H : M → Tree n Y q) : sum {a} H = H a := by
  induction q with
  | zero => simp only [sum,Finset.sum_singleton,pair_values]
  | succ q ih =>
    have hs : Support.unions {a} (fun j => (H j).support) = (H a).support := by apply Support.ext; intro t; simp
    simp only [sum,Finset.sum_singleton,hs,ih]
    exact step_eta _
omit [DecidableEq I] in
theorem local_origin {D : I → Tree n Y (q+1)} (hd : ∀ i, (D i).Clean)
    (H : List I → Tree n Y q) : (local_terms D H hd).index 0 = {[]} := by
  obtain ⟨a,ha,h⟩ := exists_gap D hd
  ext w
  rw [Local.mem_index,Finset.mem_singleton]
  constructor
  · rintro ⟨t,ht,hu⟩
    have he := (mixed_bound D h _ w ht).trans hu
    by_contra hn
    exact (mul_pos (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hn)) ha).not_ge he
  rintro rfl
  exact ⟨0,rfl,le_rfl⟩
theorem operation_center {D : I → Tree n Y (q+1)} (hd : ∀ i, (D i).Clean) (F : (I → ℂ) → ℂ) :
    (operation D hd F).next 0 = operation (centers D) (fun i => (hd i).2) F := by
  let H := fun w => operation (centers D) (fun i => (hd i).2) (divided F w)
  change sum ((local_terms D H hd).index 0) (fun w => (terms D H w).next 0) = _
  rw [local_origin hd,sum_singleton]
  simp only [terms,mixed,lift,next,ite_true,H,divided_nil]
theorem operation_clean : (operation D hd F).Clean := by
  induction q with
  | zero => rfl
  | succ q ih =>
    refine ⟨?_,?_⟩
    · obtain ⟨a,ha,h⟩ := exists_gap D hd
      intro t ht
      obtain ⟨w,hw⟩ := mem_iUnion.mp ht
      exact (mul_nonneg (Nat.cast_nonneg _) ha.le).trans (mixed_bound D h _ w hw)
    rw [operation_center]
    exact ih _ _
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {U : Set (I → ℂ)}
omit [DecidableEq I] in
theorem analytic_tipFeed (hD : ∀ i, (D i).Legal J) : AnalyticOnNhd ℂ (tipFeed D) J := by
  induction q with
  | zero =>
    intro y hy
    refine AnalyticAt.pi fun i => ?_
    have h := hD i
    rw [← pair_values (D i)] at h
    exact h true y hy
  | succ q ih => exact ih _ (fun i => (hD i).unroll.2 0)
theorem legal_operation (hD : ∀ i, (D i).Legal J) (hU : MapsTo (tipFeed D) J U)
    (hF : AnalyticOnNhd ℂ F U) : (operation D hd F).Legal J := by
  induction q generalizing F with
  | zero => exact fun _ y hy => (hF _ (hU hy)).comp (analytic_tipFeed D hD y hy)
  | succ q ih =>
    apply Local.legal_collect
    intro w
    exact legal_mixed D hD (ih _ _ _ (fun i => (hD i).unroll.2 0) hU (analytic_divided hF w)) w
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.RawOperation
section -- module Hilbert16.Flags.ApplyOperation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer Generated TrialSegment
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I]
public def CompactFeed (ord : β × ℂ → Y) (S : Set (I → ℂ)) :
    {q : ℕ} → (I → Tree n Y q) → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h =>
    (∃ K ⊆ S, IsCompact K ∧ ∀ᶠ x in T.points 0 (T.annulus (top h)), Tree.feed D (T.point ord x) ∈ K) ∧
      CompactFeed ord S (Tree.centers D) ((Nat.le_succ _).trans h)
variable {ord : β × ℂ → Y} {S : Set (I → ℂ)} {J K : Set Y}
  {D : I → Tree n Y q} {h : q ≤ n+1} {F : (I → ℂ) → ℂ}
  [m.NeBot]
omit [DecidableEq I] in
theorem compact_feed {i : Fin (n+1)} (hi : q = i.val) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hl : ∀ j, (D j).Legal J)
    (hd : ∀ i,(D i).Clean) (ht : MapsTo (Tree.tipFeed D) J S) (hc : T.CompactFeed ord S D h) :
    ∃ V ⊆ S, IsCompact V ∧ ∀ᶠ x in T.points 0 (T.collar i ε), Tree.feed D (T.point ord x) ∈ V := by
  cases q with
  | zero =>
    let g := Tree.tipFeed D
    have ha : ContinuousOn g K := fun _ hy => (Tree.analytic_tipFeed D hl _ (hk hy)).continuousAt.continuousWithinAt
    refine ⟨g '' K,image_subset_iff.mpr (fun _ hy => ht (hk hy)),ho.compact.image_of_continuousOn ha,?_⟩
    filter_upwards [ho.mem.filter_mono ((T.collar_zone i 0 he).trans (T.zone_le (Fin.zero_le _) 0))] with x hx
    rw [Tree.feed_tip D hd]
    exact mem_image_of_mem _ hx
  | succ q =>
    obtain ⟨V,hv,hc,hb⟩ := hc.1
    exact ⟨V,hv,hc,hb.filter_mono (T.collar_annulus_of (j := top h)
      (by change q ≤ i.val; omega) (by change i.val ≤ q+1; omega) 0 he)⟩
theorem fits_operation (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ j, (D j).Legal J) (hd : ∀ j, (D j).Clean) (hf : ∀ j, T.Fits ord (D j) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hc : T.CompactFeed ord S D h) (hF : AnalyticOnNhd ℂ F S) :
    T.Fits ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hl₀ (j) : (D₀ j).Legal J := (hl j).unroll.2 0
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : T.Fits ord (D₀ j) ((Nat.le_succ _).trans h) := (hf j).unroll.2.1 0
    let H := fun w => Tree.operation D₀ hd₀ (divided F w)
    let Q := Tree.terms D H
    have hQ : Tree.Local Q := Tree.local_terms D H hd
    have hh (w) : T.Rows J ord (Q w) h :=
      Rows.mixed (fun j => (hf j).rows (hl j))
        (Tree.legal_operation D₀ hd₀ _ hl₀ ht (analytic_divided hF w))
        (ih hl₀ hd₀ hf₀ ht hc.2 (analytic_divided hF w)) hk ho w
    let i := top h
    obtain ⟨M,hM,hm,hu⟩ := hc.1
    have hr : T.Regular i 0 (T.annulus i) (T.eval ord (F ∘ Tree.feed D)) :=
      PoleRegular.compose (fun j => (hf j).row.pole) hm hu (hF.mono hM)
    change T.Fits ord (hQ.collect (F ∘ Tree.feed D)) h
    refine (Rows.collect hQ hh ?_).fits hr.row_of
    intro d ε he
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap D hd
    obtain ⟨N,hN⟩ := exists_nat_gt (d / (a/2/2))
    have hN' : d < N * (a/2/2) := (div_lt_iff₀ (by positivity)).mp hN
    refine ⟨short I N,?_,?_⟩
    · intro w hw
      obtain ⟨t,ht,hd⟩ := (hQ.mem_index d w).mp hw
      exact Tree.terms_short D H hgap ha (hN'.trans_le (by gcongr; linarith)) ht hd
    let b := Tree.feed D₀ ∘ T.point ord
    let z := fun x j => (D j).increment.root (T.point ord x)
    let g := T.points 0 (T.collar i ε)
    obtain ⟨V,hv,hc',hb⟩ := T.compact_feed (i := i) rfl he hk ho hl₀ hd₀ ht hc.2
    have hv' : Tendsto (T.re i) g atTop := (T.re_large _ _).mono_left (T.collar_zone i 0 he)
    have hz (j) : Expansion.Estimate g (T.re i) (fun x => z x j) (a/2) :=
      (((hf j).rows (hl j)).increment hk ho).gap (hgap j) (half_lt_self ha) he
    have hs := taylor_estimate (b := b) (z := z) hv' hc' (hF.mono hv)
      hb (half_pos ha) hz hN'
    have he₀ (x) : b x + z x = Tree.feed D (T.point ord x) := by
      ext j
      exact add_sub_cancel _ _
    have he₁ (x) : taylor F (b x) (z x) N = (∑ w ∈ short I N, T.eval ord (Q w).root) x := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Q,Tree.terms,eval,Tree.mixed_root,H,Tree.operation_root,comp_apply]
      rfl
    simp only [he₀,he₁] at hs
    exact hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.ApplyOperation
section -- module Hilbert16.Flags.Paired
noncomputable section
open Set
namespace Hilbert16.Flags
namespace Exponent
variable {n : ℕ}
public def toList (x : Exponent n) : List ℝ := List.ofFn (ofLex x)
@[simp] theorem length_toList (x : Exponent n) : x.toList.length = n := List.length_ofFn
theorem toList_injective : Function.Injective (toList (n := n)) :=
  fun _ _ h => congrArg toLex (List.ofFn_inj.mp h)
theorem exists_toList {l : List ℝ} (h : l.length = n) : ∃ x : Exponent n, x.toList = l :=
  h ▸ ⟨toLex l.get,List.ofFn_get l⟩
theorem toList_succ (x : Exponent (n+1)) : x.toList = head x :: (tail x).toList :=
  List.ofFn_succ
@[simp] theorem toList_cons (a : ℝ) (x : Exponent n) :
    (cons a x).toList = a :: x.toList := by simp [toList_succ]
end Exponent
open Exponent
namespace Series
variable {n : ℕ} {R : Type} [CommRing R]
public def array : {n : ℕ} → Series n R → List ℝ → R
  | 0, x, [] => x.coeff 0
  | _ + 1, x, a :: l => array (x.child a) l
  | _, _, _ => 0
theorem array_child (x : Series (n+1) R) (a : ℝ) (l : List ℝ) :
    (x.child a).array l = x.array (a :: l) := rfl
@[simp] theorem array_toList (x : Series n R) (e : Exponent n) :
    x.array e.toList = x.coeff e := by
  induction n with
  | zero =>
    have h : e = 0 := Subsingleton.elim _ _
    simp [toList,h,array]
  | succ n ih => rw [toList_succ, ← array_child, ih, coeff_child, cons_head_tail]
theorem array_zero_of_length_ne (x : Series n R) (l : List ℝ)
    (h : l.length ≠ n) : x.array l = 0 := by
  induction n generalizing l with
  | zero => cases l <;> simp_all [array]
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => exact ih (x.child a) l (by simpa using h)
@[simp] theorem array_zero (l : List ℝ) : (0 : Series n R).array l = 0 := by
  by_cases h : l.length = n
  · obtain ⟨e,rfl⟩ := exists_toList h
    simp
  · exact array_zero_of_length_ne _ l h
theorem array_eq_zero_iff {x : Series n R} : (∀ l, x.array l = 0) ↔ x = 0 := by
  constructor
  · intro h
    exact ext fun e => by simpa using h e.toList
  · rintro rfl l
    exact array_zero l
public def pair (x y : Series n R) : Series n (R × R) :=
  ofCoeff (fun a => (x.coeff a, y.coeff a)) ((x.tree.union y.tree).mono (by
    intro a ha
    by_cases hx : x.coeff a = 0
    · exact .inr (fun hy => ha (Prod.ext hx hy))
    · exact .inl hx))
@[simp] theorem coeff_pair (x y : Series n R) (a : Exponent n) :
    (pair x y).coeff a = (x.coeff a, y.coeff a) := rfl
@[simp] theorem child_pair (x y : Series (n+1) R) (a : ℝ) :
    (pair x y).child a = pair (x.child a) (y.child a) := ext fun _ => rfl
theorem support_pair (x y : Series n R) : (pair x y).support = x.support ∪ y.support := by
  ext e
  change (x.coeff e,y.coeff e) ≠ (0,0) ↔ x.coeff e ≠ 0 ∨ y.coeff e ≠ 0
  simp only [ne_eq,Prod.mk.injEq,not_and_or]
theorem children_pair (x y : Series (n+1) R) :
    (pair x y).children = x.children ∪ y.children := by
  simp [children,support_pair,image_union]
theorem array_pair (x y : Series n R) (l : List ℝ) :
    (pair x y).array l = (x.array l, y.array l) := by
  by_cases h : l.length = n
  · obtain ⟨e,rfl⟩ := exists_toList h
    simp
  · simp only [array_zero_of_length_ne _ _ h]; rfl
theorem pair_eq_zero_iff {x y : Series n R} : pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← array_eq_zero_iff, ← array_eq_zero_iff (x := x), ← array_eq_zero_iff (x := y)]
  simp only [array_pair,Prod.mk_eq_zero,forall_and]
theorem shift_pair (ν : Exponent n) (x y : Series n R) :
    shift ν (pair x y) = pair (shift ν x) (shift ν y) := ext fun _ => by simp
theorem nonnegative_pair {x y : Series n R} :
    (pair x y).Nonnegative ↔ x.Nonnegative ∧ y.Nonnegative := by
  simp only [Nonnegative,coeff_pair,Prod.mk_eq_zero,forall_and]
end Series
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Paired
section -- module Hilbert16.Flags.RawArray
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer
open Flags Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Type} [CommRing R]
public structure Read (J : Set Y) (R : Type) [CommRing R] where
  map : (Y → ℂ) → R
  zero : map 0 = 0
  add : ∀ {f g}, AnalyticOnNhd ℂ f J → AnalyticOnNhd ℂ g J → map (f+g) = map f + map g
  mul : ∀ {f g}, AnalyticOnNhd ℂ f J → AnalyticOnNhd ℂ g J → map (f*g) = map f * map g
public def Read.values (J : Set Y) : Read J (J → ℂ) where
  map f y := f y
  zero := rfl
  add _ _ := rfl
  mul _ _ := rfl
public def Read.germ (b : Y) (hb : b ∈ J) : Read J (AnalyticGerm ℂ ℂ b) where
  map f := if h : AnalyticAt ℂ f b then AnalyticGerm.of f h else 0
  zero := by rw [dif_pos (show AnalyticAt ℂ (0 : Y → ℂ) b from analyticAt_const)]; rfl
  add h k := by
    simp only [dif_pos (h _ hb),dif_pos (k _ hb),dif_pos ((h _ hb).add (k _ hb))]
    rfl
  mul h k := by
    simp only [dif_pos (h _ hb),dif_pos (k _ hb),dif_pos ((h _ hb).mul (k _ hb))]
    rfl
variable (φ : Read J R)
theorem Read.sum {I : Type} {F : I → Y → ℂ} (s : Finset I) (h : ∀ i ∈ s, AnalyticOnNhd ℂ (F i) J) :
    φ.map (∑ i ∈ s, F i) = ∑ i ∈ s, φ.map (F i) := by
  induction s using Finset.induction with
  | empty => exact φ.zero
  | @insert i s hi ih =>
    have h' (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,φ.add (h i (by simp))
      (fun y hy => Finset.analyticAt_sum _ fun j hj => h' j hj y hy),ih h']
namespace Tree
variable {D : Tree n Y q}
section
variable (σ : Bool)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sideArray_next (D : Tree n Y (q+1)) (t : ℝ) (w : List ℝ) :
    D.sideArray σ (t::w) = (D.next t).sideArray σ w := by cases D; rfl
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sideArray_wrong {w : List ℝ} (h : w.length ≠ q) : D.sideArray σ w = 0 := by
  induction D generalizing w with
  | pair F => cases w <;> simp_all [sideArray]
  | step V S H ih =>
    cases w with
    | nil => rfl
    | cons t w => exact ih t (by simpa using h)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sum_sideArray {I : Type} (s : Finset I) (F : I → Tree n Y q) (w : List ℝ) :
    (sum s F).sideArray σ w = ∑ i ∈ s, (F i).sideArray σ w := by
  induction q generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact Finset.sum_congr rfl fun i _ => by cases F i; rfl
    | cons t w => simp [sideArray_wrong]
  | succ q ih =>
    cases w with
    | nil => simp [sideArray_wrong]
    | cons t w => simpa only [sideArray_next,sum,next] using ih (fun i => (F i).next t) w
theorem Legal.analytic_sideArray (h : D.Legal J) (w : List ℝ) : AnalyticOnNhd ℂ (D.sideArray σ w) J := by
  induction D generalizing w with
  | pair F => cases w with
    | nil => exact h σ
    | cons _ _ => exact fun _ _ => analyticAt_const
  | step V S H ih => cases w with
    | nil => exact fun _ _ => analyticAt_const
    | cons t w => exact ih t (h.2 t) w
end
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem array_next (D : Tree n Y (q+1)) (t : ℝ) (w : List ℝ) :
    D.array (t::w) = (D.next t).array w := by cases D; rfl
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem array_wrong {w : List ℝ} (h : w.length ≠ q) : D.array w = 0 := by
  induction D generalizing w with
  | pair F => cases w <;> simp_all [array,sideArray]
  | step V S H ih =>
    cases w with
    | nil => rfl
    | cons t w => exact ih t (by simpa using h)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem sum_array {I : Type} (s : Finset I) (F : I → Tree n Y q) (w : List ℝ) :
    (sum s F).array w = ∑ i ∈ s, (F i).array w := by
  induction q generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact Finset.sum_congr rfl fun i _ => by cases F i; rfl
    | cons t w => simp [array_wrong]
  | succ q ih =>
    cases w with
    | nil => simp [array_wrong]
    | cons t w => simpa only [array_next,sum,next] using ih (fun i => (F i).next t) w
theorem Legal.analytic_array (h : D.Legal J) (w : List ℝ) : AnalyticOnNhd ℂ (D.array w) J := by
  induction D generalizing w with
  | pair F => cases w with
    | nil => exact h true
    | cons _ _ => exact fun _ _ => analyticAt_const
  | step V S H ih => cases w with
    | nil => exact fun _ _ => analyticAt_const
    | cons t w => exact ih t (h.2 t) w
theorem Legal.tree (h : D.Legal J) : TreeSupport (Function.support (fun e : Exponent q => φ.map (D.array e.toList))) := by
  induction D with
  | pair F => trivial
  | step V S H ih =>
    refine ⟨S.finite.mono ?_,fun t => ?_⟩
    · rintro a ⟨e,he,rfl⟩
      by_contra hn
      apply he
      simp [toList_succ,array,sideArray,h.1 _ hn,φ.zero]
    simpa only [fiber,preimage_ofPred_eq,Function.support,toList_cons,array,sideArray] using ih t (h.2 t)
public def formal (D : Tree n Y q) : Series q R :=
  if h : D.Legal J then Series.ofCoeff (fun e => φ.map (D.array e.toList)) (h.tree φ) else 0
theorem formal_coeff (h : D.Legal J) (e : Exponent q) :
    (D.formal φ).coeff e = φ.map (D.array e.toList) := by rw [formal,dif_pos h]; rfl
theorem formal_array (h : D.Legal J) (w : List ℝ) :
    (D.formal φ).array w = φ.map (D.array w) := by
  by_cases he : w.length = q
  · obtain ⟨e,rfl⟩ := exists_toList he
    rw [Series.array_toList,formal_coeff φ h]
  rw [Series.array_zero_of_length_ne _ _ he,array_wrong he,φ.zero]
@[simp] theorem formal_zero : (0 : Tree n Y q).formal φ = 0 :=
  Series.ext fun e => by rw [formal_coeff φ (legal_zero J),zero_array,φ.zero,Series.coeff_zero]
theorem formal_child {D : Tree n Y (q+1)} (h : D.Legal J) (t : ℝ) :
    (D.formal φ).child t = (D.next t).formal φ := by
  refine Series.ext fun e => ?_
  rw [Series.coeff_child,formal_coeff φ h,toList_cons,array_next,formal_coeff φ (h.unroll.2 _)]
theorem formal_sum {I : Type} (s : Finset I) {F : I → Tree n Y q} (h : ∀ i ∈ s, (F i).Legal J) :
    (sum s F).formal φ = ∑ i ∈ s, (F i).formal φ := by
  refine Series.ext fun e => ?_
  rw [formal_coeff φ (legal_sum _ h),sum_array,φ.sum s (fun i hi => (h i hi).analytic_array _),Series.coeff_sum]
  exact Finset.sum_congr rfl fun i hi => (formal_coeff φ (h i hi) e).symm
end Tree
end Hilbert16.Transfer
end
end -- module Hilbert16.Flags.RawArray
section -- module Hilbert16.Flags.RawConvolution
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Type} [CommRing R] (φ : Read J R)
theorem formal_pair {F : Bool → Y → ℂ} (h : (pair (n := n) F).Legal J) :
    (pair (n := n) F).formal φ = Series.single 0 (φ.map (F true)) := by
  refine Series.ext fun e => ?_
  have he : e = 0 := Subsingleton.elim _ _
  rw [formal_coeff φ h,he]
  simp [toList,array,sideArray]
theorem formal_tip {F : Y → ℂ} (h : AnalyticOnNhd ℂ F J) :
    (tip (n := n) F).formal φ = Series.single 0 (φ.map F) := by
  exact formal_pair φ (F := fun _ => F) (fun _ => h)
theorem children_subset {D : Tree n Y (q+1)} (h : D.Legal J) :
    (D.formal φ).children ⊆ D.support.set := by
  intro a ha
  by_contra hn
  apply Series.mem_children.mp ha
  rw [formal_child φ h,h.unroll.1 _ hn,formal_zero]
theorem formal_product {D E : Tree n Y q} (hf : D.Legal J) (hg : E.Legal J) :
    (D.product E).formal φ = D.formal φ * E.formal φ := by
  induction q with
  | zero =>
    obtain ⟨f⟩ := D
    obtain ⟨g⟩ := E
    change (pair (f*g)).formal φ = _
    have hp : (pair (n := n) (f*g)).Legal J := hf.product hg
    rw [formal_pair φ hp,formal_pair φ hf,formal_pair φ hg,Series.single_mul_single,zero_add,
      Pi.mul_apply,φ.mul (hf true) (hg true)]
  | succ q ih =>
    suffices hs : ∀ a, ((D.product E).formal φ).child a = (D.formal φ * E.formal φ).child a by
      exact Series.ext fun e => by simpa using congrArg (fun x : Series q R => x.coeff (tail e)) (hs (head e))
    intro a
    rw [formal_child φ (hf.product hg),Series.child_mul]
    let F := fun p : ℝ × ℝ => (D.next p.1).product (E.next p.2)
    let I := D.support.pairs E.support a
    change (sum I F).formal φ = _
    have hl (p) : (F p).Legal J := (hf.unroll.2 _).product (hg.unroll.2 _)
    rw [formal_sum φ _ (fun p _ => hl p)]
    have he (p) : (F p).formal φ = (D.formal φ).child p.1 * (E.formal φ).child p.2 := by
      rw [formal_child φ hf,formal_child φ hg]
      exact ih (hf.unroll.2 _) (hg.unroll.2 _)
    simp_rw [he]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨hu,hv,hw⟩ := Series.mem_childPairs.mp hp
      exact (Support.mem_pairs _ _).mpr ⟨children_subset φ hf hu,children_subset φ hg hv,hw⟩
    intro p hp hn
    by_cases hu : (D.formal φ).child p.1 = 0
    · rw [hu,zero_mul]
    have hv : (E.formal φ).child p.2 = 0 := by
      by_contra hv
      exact hn (Series.mem_childPairs.mpr ⟨Series.mem_children.mpr hu,Series.mem_children.mpr hv,
        ((Support.mem_pairs _ _).mp hp).2.2⟩)
    rw [hv,mul_zero]
theorem formal_values_zero {D : Tree n Y q} (h : D.Legal J) :
    D.formal (Read.values J) = 0 ↔ ∀ w y, y ∈ J → D.array w y = 0 := by
  rw [← Series.array_eq_zero_iff]
  constructor
  · intro he w y hy
    exact congrFun ((formal_array _ h w).symm.trans (he w)) ⟨y,hy⟩
  intro he w
  rw [formal_array _ h w]
  exact funext fun y => he w _ y.2
theorem formal_germ_zero {D : Tree n Y q} (h : D.Legal J) (ho : IsOpen J) (hc : IsPreconnected J)
    {b : Y} (hb : b ∈ J) : D.formal (Read.germ b hb) = 0 ↔ ∀ w y, y ∈ J → D.array w y = 0 := by
  rw [← Series.array_eq_zero_iff]
  have he (w) : (D.formal (Read.germ b hb)).array w = 0 ↔ D.array w =ᶠ[𝓝 b] 0 := by
    rw [formal_array _ h w]
    simp only [Read.germ,dif_pos (h.analytic_array w b hb),AnalyticGerm.of_eq_zero]
  simp_rw [he]
  exact ⟨fun h' w _ hy => (h.analytic_array w).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hb (h' w) hy,
    fun h' w => (ho.eventually_mem hb).mono fun _ hy => h' w _ hy⟩
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.RawConvolution
section -- module Hilbert16.Flags.FrozenJets
noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open JetRate Implicit
variable {ι I R : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {χ : Multiplicative (Exponent 1) →* BandGerm l x}
  {κ : ℝ} {k : ℕ} {J : Matrix I I R} {B : I → List I → Series 1 R} {W : Finset (List I)}
theorem bounds_charge (h : S.Bounds (bandGrade hU x 0 k) φ χ κ J B W)
    {ε : ℝ} (he : 0 ≤ ε) : S.Bounds (bandGrade hU x ε k) φ χ κ J B W where
  monomial a := charge_band hU (h.monomial a) he
  jacobian i j := charge_band hU (h.jacobian i j) he
  inverse i j := charge_band hU (h.inverse i j) he
  coefficient i w hw a ha := charge_band hU (h.coefficient i w hw a ha) he
theorem compare_jet_germs (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
    (hc : S.Bounds (bandGrade hU x 0 k) φ χ κ J B W)
    {D T : I → X → ℂ} (hT : ∀ i, toBand l x (T i) = S.approximation φ χ κ J B i)
    {a b : ℝ} (hb : 0 < b) (ha : a ≤ κ) (hd : ∀ i, JetRate l U x 0 k 0 (D i))
    (hs : ∀ i, Rate l U b (D i ∘ x))
    (hr : ∀ i, (bandGrade hU x 0 k).holds a
      (S.model φ χ κ J B W (fun j => toBand l x (D j)) i)) (i : I) :
    JetRate l U x 0 k a (D i - T i) := by
  apply JetRate.discharge
  intro ε he
  have hd' (j) : (bandGrade hU x ε k).holds (min b ε) (toBand l x (D j)) :=
    ⟨D j,rfl,(hd j).improve (hs j) he.le⟩
  have H := S.compare_frozen h hW hJ (S.bounds_charge hU hc he.le) (lt_min hb he) ha hd'
    (fun j => charge_band hU (hr j) he.le) i
  rw [← hT i,← map_sub] at H
  exact (bandGrade_iff hU).mp H
variable (r : R → X → ℂ) (Z : X → ℂ)
public def physical (κ : ℝ) (F : Series 1 R) : X → ℂ :=
  ∑ a ∈ S.below κ, r (F.coeff a) * character Z (.ofAdd a)
public def physicalModel (κ : ℝ) (J : Matrix I I R) (B : I → List I → Series 1 R)
    (W : Finset (List I)) (D : I → X → ℂ) (i : I) : X → ℂ :=
  (∑ j, r (J i j) * D j) + ∑ w ∈ W, S.physical r Z κ (B i w) * (w.map D).prod
variable (hφ : ∀ c, toBand l x (r c) = φ c)
include hφ
omit [NormedSpace ℝ X] in
theorem toBand_physical (F : Series 1 R) :
    toBand l x (S.physical r Z κ F) = S.value φ (frozen l x Z) κ F := by
  simp only [physical,map_sum,map_mul,hφ,value_eq]
  rfl
omit [NormedSpace ℝ X] in
theorem toBand_physicalModel (D : I → X → ℂ) (i : I) :
    toBand l x (S.physicalModel r Z κ J B W D i) =
      S.model φ (frozen l x Z) κ J B W (fun j => toBand l x (D j)) i := by
  simp only [physicalModel,map_add,map_sum,map_mul,hφ,S.toBand_physical r Z hφ,
    map_list_prod,List.map_map,Function.comp_def]
  rfl
theorem physical_bounds (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i)
    (hj : ∀ i j, JetRate l U x 0 k 0 (r (J i j)))
    (hj' : ∀ i j, JetRate l U x 0 k 0 (r (J⁻¹ i j)))
    (hc : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, JetRate l U x 0 k 0 (r ((B i w).coeff a))) :
    S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B W where
  monomial a := frozen_bound hU hz he a
  jacobian i j := ⟨_,hφ _,hj i j⟩
  inverse i j := ⟨_,hφ _,hj' i j⟩
  coefficient i w hw a ha := ⟨_,hφ _,hc i w hw a ha⟩
theorem compare_physical (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B W)
    {D : I → X → ℂ} {a b : ℝ} (hb : 0 < b) (ha : a ≤ κ)
    (hd : ∀ i, JetRate l U x 0 k 0 (D i)) (hs : ∀ i, Rate l U b (D i ∘ x))
    (hr : ∀ i, JetRate l U x 0 k a (S.physicalModel r Z κ J B W D i)) (i : I) :
    JetRate l U x 0 k a (D i - S.physical r Z κ (S.implicitRoot J B i)) := by
  exact S.compare_jet_germs hU h hW hJ hc (fun j => S.toBand_physical r Z hφ _) hb ha hd hs
    (fun j => ⟨_,S.toBand_physicalModel r Z hφ D j,hr j⟩) i
theorem residual_physical (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B W) (i : I) :
    JetRate l U x 0 k κ
      (S.physicalModel r Z κ J B W (fun j => S.physical r Z κ (S.implicitRoot J B j)) i) := by
  apply (bandGrade_iff hU).mp
  rw [S.toBand_physicalModel r Z hφ]
  simp only [S.toBand_physical r Z hφ]
  exact S.model_bound h hW hJ hc i
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.FrozenJets
section -- module Hilbert16.Flags.TaylorTower
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι I : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k N : ℕ} {a b : ℝ}
theorem derivative_sum {α : Type} {V : Finset α} {f g : α → ℝ × X → ℂ}
    (hs : ∀ i ∈ V, Smooth l x (k+1) (f i))
    (h : ∀ i ∈ V, NearEq (zone l) (sample x) (dt (f i)) (g i)) :
    NearEq (zone l) (sample x) (dt (∑ i ∈ V, f i)) (∑ i ∈ V, g i) := by
  classical
  induction V using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Eventually.of_forall fun _ => Eventually.of_forall fun z => by simp [dt]
  | insert i V hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have ht := hs i (Finset.mem_insert_self _ _)
    have hu (j) (hj : j ∈ V) := hs j (Finset.mem_insert_of_mem hj)
    filter_upwards [ht.near,(Smooth.sum hu).near,h i (Finset.mem_insert_self _ _),
      ih hu (fun _ hj => h _ (Finset.mem_insert_of_mem hj))] with p h₁ h₂ h₃ h₄
    filter_upwards [h₁,h₂,h₃,h₄] with z hd hd' he he'
    change first (fderiv ℝ _ z) = _
    rw [fderiv_add hd hd',map_add]
    exact congrArg₂ (· + ·) he he'
theorem derivative_mul {f g : ℝ × X → ℂ} {v : X → ℂ} (hf : Smooth l x (k+1) f)
    (hv : Smooth l x (k+1) (constantAlong v)) (hd : NearEq (zone l) (sample x) (dt f) g) :
    NearEq (zone l) (sample x) (dt (f * constantAlong v)) (g * constantAlong v) := by
  filter_upwards [hf.near,(hf.product hv).near,hd] with i h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with p hd hd' he
  have hm := ((hasDerivAt hd).mul_const (v p.2)).unique (hasDerivAt hd')
  rw [he] at hm
  exact hm.symm
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem constantAlong_prod (D : I → X → ℂ) (w : List I) :
    constantAlong (w.map D).prod = (w.map (fun i => constantAlong (D i))).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change constantAlong (D i) * constantAlong (w.map D).prod = _
    rw [ih]; rfl
variable [Fintype I] [DecidableEq I] (C : List I → ℝ × X → ℂ) (D : I → X → ℂ)
public def tower (j : ℕ) : ℝ × X → ℂ :=
  ∑ w ∈ level I j, C w * constantAlong (w.map D).prod
public structure Data (l : Filter ι) (U : ι → ℝ) (x : ι → X) (k N : ℕ) (b : ℝ) : Prop where
  smooth : ∀ w, w.length < N → Smooth l x (k+1) (C w)
  directions : ∀ i, Smooth l x (k+1) (constantAlong (D i))
  derivative : ∀ w, w.length < N → NearEq (zone l) (sample x)
    (dt (C w)) (∑ i, C (i :: w) * constantAlong (D i))
  last : ∀ w, w.length = N → Bounds l U x k 0 (C w)
  small : ∀ i, JetRate l U x 0 k b (D i)
namespace Data
variable {C D} (h : Data C D l U x k N b)
include h
omit [DecidableEq I] in
theorem factor (w : List I) : Smooth l x (k+1) (constantAlong (w.map D).prod) := by
  rw [constantAlong_prod]
  exact Smooth.word h.directions w
theorem tower_smooth (j : ℕ) (hj : j < N) : Smooth l x (k+1) (tower C D j) :=
  Smooth.sum fun w hw => (h.smooth w ((mem_level.mp hw).trans_lt hj)).product (h.factor w)
theorem tower_deriv (j : ℕ) (hj : j < N) :
    NearEq (zone l) (sample x) (dt (tower C D j)) (tower C D (j+1)) := by
  have he : tower C D (j+1) = ∑ w ∈ level I j,
      (∑ i, C (i :: w) * constantAlong (D i)) * constantAlong (w.map D).prod := by
    rw [tower,sum_level_succ]
    simp only [List.map_cons,List.prod_cons,Finset.sum_mul,mul_assoc]
    rfl
  rw [he]
  apply derivative_sum (k := k)
  · exact fun w hw => (h.smooth w ((mem_level.mp hw).trans_lt hj)).product (h.factor w)
  · intro w hw
    have hv := (mem_level.mp hw).trans_lt hj
    exact derivative_mul (h.smooth w hv) (h.factor w) (h.derivative w hv)
theorem tower_bound (hU : Tendsto U l atTop) : Bounds l U x k (N*b) (tower C D N) := by
  let G := JetRate.grade (zone l) (U ∘ Prod.fst) (hU.comp tendsto_fst) (sample x) 0 k
  apply G.sum
  intro w hw
  have he := mem_level.mp hw
  have ht := (JetRate.grade l U hU x 0 k).word_bound h.small w
  rw [he] at ht
  exact G.left (h.last w he) (constantAlong_bound hU ht)
end Data
public def scaled (w : List I) : X → ℂ := fun z => (w.length.factorial : ℂ)⁻¹ * C w (0,z)
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem tower_poly (N : ℕ) : cut 1 (poly (tower C D) N) =
    ∑ w ∈ short I N, scaled C w * (w.map D).prod := by
  rw [sum_short]
  funext z
  simp only [cut,poly,tower,Finset.sum_apply,Finset.smul_sum,Pi.mul_apply,
    constantAlong,Function.comp_apply,scaled,divided,one_pow,one_div]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w hw
  rw [mem_level.mp hw,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_assoc]
theorem Data.taylor (h : Data C D l U x k N b) (hU : Tendsto U l atTop) :
    JetRate l U x 0 k (N*b) (cut 1 (C []) - ∑ w ∈ short I N, scaled C w * (w.map D).prod) := by
  have H := taylor_endpoint (tower C D) hU N h.tower_smooth h.tower_deriv (h.tower_bound hU)
  have he : tower C D 0 = C [] := by
    funext z
    simp [tower,level,constantAlong]
  rwa [he,tower_poly] at H
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.TaylorTower
section -- module Hilbert16.Flags.TaylorProjection
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
namespace TrialSegment
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [CommRing T]
public def lost (e : I ↪ A) (N : ℕ) := short A N \ (short I N).image (List.map e)
theorem project_words (e : I ↪ A) (N : ℕ) (G : Grade T) {b : ℝ} (D : A → T)
    (C : List A → T) (B : List I → T) (hD : ∀ i, G.holds 0 (D i))
    (hC : ∀ w ∈ lost e N, G.holds b (C w))
    (hB : ∀ w ∈ short I N, G.holds b (C (w.map e) - B w)) :
    G.holds b ((∑ w ∈ short A N, C w * (w.map D).prod) -
      ∑ w ∈ short I N, B w * (w.map (D ∘ e)).prod) := by
  have hs : (short I N).image (List.map e) ⊆ short A N := by
    rintro _ h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    simpa using hw
  rw [← Finset.sum_sdiff hs, Finset.sum_image e.injective.list_map.injOn, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine G.add (G.sum fun w hw => G.right (hC w hw) (G.word hD w)) (G.sum fun w hw => ?_)
  rw [List.map_map,← sub_mul]
  exact G.right (hB w hw) (G.word (fun i => hD (e i)) w)
public def linear (J : I → T) (w : List I) := ∑ j, if w = [j] then J j else 0
theorem linear_sum (J D : I → T) {N : ℕ} (hN : 1 < N) :
    ∑ w ∈ short I N, linear J w * (w.map D).prod = ∑ j, J j * D j := by
  simp only [linear,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq']
  simp [hN]
theorem choose_order (W : Finset (List I)) (a b : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, 1 < N ∧ a ≤ N*b ∧ W ⊆ short I N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (a / b)
  let N := k + W.sup List.length + 2
  have hk' : k ≤ N := by dsimp [N]; omega
  refine ⟨N,by dsimp [N]; omega,((div_lt_iff₀ hb).mp hk).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hb.le),?_⟩
  intro w hw
  have hh := Finset.le_sup (f := List.length) hw
  apply mem_short.mpr
  dsimp [N]
  omega
variable {ι : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k N : ℕ} {a b : ℝ}
  {C : List A → ℝ × X → ℂ} {D : A → X → ℂ}
theorem Data.project (h : Data C D l U x k N b) (hU : Tendsto U l atTop)
    (hb : 0 ≤ b) (ha : a ≤ N*b) (e : I ↪ A) (B : List I → X → ℂ)
    (hc : ∀ w ∈ lost e N, JetRate l U x 0 k a (scaled C w))
    (he : ∀ w ∈ short I N, JetRate l U x 0 k a (scaled C (w.map e) - B w)) :
    JetRate l U x 0 k a (cut 1 (C []) - ∑ w ∈ short I N, B w * (w.map (D ∘ e)).prod) := by
  let G := JetRate.grade l U hU x 0 k
  have ht := project_words e N G D (scaled C) B (fun i => (h.small i).weaken hb) hc he
  have he' := G.add ((Data.taylor C D h hU).weaken ha) ht
  rw [sub_add_sub_cancel] at he'
  exact he'
end TrialSegment
namespace Spectrum
open TrialSegment
variable {I R : Type} {X : Type} [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable (r : R → X → ℂ) (Z : X → ℂ) (κ : ℝ)
  (J : Matrix I I R) (B : I → List I → Series 1 R)
public def modelCoeff (i : I) (w : List I) : X → ℂ :=
  linear (fun j => r (J i j)) w + S.physical r Z κ (B i w)
theorem physicalModel_eq (D : I → X → ℂ) (i : I) {N : ℕ} (hN : 1 < N) :
    S.physicalModel r Z κ J B (short I N) D i =
      ∑ w ∈ short I N, S.modelCoeff r Z κ J B i w * (w.map D).prod := by
  simp only [physicalModel,modelCoeff,add_mul,Finset.sum_add_distrib,linear_sum _ _ hN]
end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.TaylorProjection
section -- module Hilbert16.Flags.ComplexWords
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {I : Type} [Fintype I] [DecidableEq I]
public def component (v : I → ℂ) : I ⊕ I → ℂ
  | .inl i => v i
  | .inr i => starRingEnd ℂ (v i)
public def wirtinger (F : (I → ℂ) →L[ℝ] ℂ) : I ⊕ I → ℂ
  | .inl i => (F (Pi.single i 1) - Complex.I * F (Pi.single i Complex.I)) / 2
  | .inr i => (F (Pi.single i 1) + Complex.I * F (Pi.single i Complex.I)) / 2
omit [Fintype I] in
theorem wirtinger_single (F : (I → ℂ) →L[ℝ] ℂ) (i : I) (z : ℂ) :
    F (Pi.single i z) =
      wirtinger F (.inl i) * z + wirtinger F (.inr i) * starRingEnd ℂ z := by
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im z).symm
  conv_lhs => rw [he,Pi.single_add,Pi.single_smul,Pi.single_smul,map_add,map_smul,map_smul]
  simp only [Complex.real_smul,wirtinger]
  have h₁ := Complex.add_conj z
  have h₂ := Complex.sub_conj z
  push_cast at h₁ h₂
  linear_combination - (F (Pi.single i 1)) / 2 * h₁ +
    Complex.I * (F (Pi.single i Complex.I)) / 2 * h₂ +
    (z.im : ℂ) * (F (Pi.single i Complex.I)) * Complex.I_mul_I
theorem wirtinger_apply (F : (I → ℂ) →L[ℝ] ℂ) (v : I → ℂ) :
    F v = ∑ j : I ⊕ I, wirtinger F j * component v j := by
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  exact Finset.sum_congr rfl fun i _ => wirtinger_single F i (v i)
variable {ι : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k N : ℕ} {b : ℝ}
public def partialWord (f : X → (I → ℂ) → ℂ) : List (I ⊕ I) → X → (I → ℂ) → ℂ
  | [] => f
  | j :: w => fun z v => wirtinger (fderiv ℝ (partialWord f w z) v) j
public def segment (c d : X → I → ℂ) (p : ℝ × X) : I → ℂ := c p.2 + p.1 • d p.2
public def along (f : X → (I → ℂ) → ℂ) (c d : X → I → ℂ) (w : List (I ⊕ I)) (p : ℝ × X) :=
  partialWord f w p.2 (segment c d p)
public def signed (d : X → I → ℂ) (j : I ⊕ I) (z : X) := component (d z) j
variable {f : X → (I → ℂ) → ℂ} {c d : X → I → ℂ}
theorem along_derivative (w : List (I ⊕ I)) (p : ℝ × X)
    (h : DifferentiableAt ℝ (partialWord f w p.2) (segment c d p))
    (hg : DifferentiableAt ℝ (along f c d w) p) :
    dt (along f c d w) p =
      (∑ j, along f c d (j :: w) * constantAlong (signed d j)) p := by
  have hd : HasDerivAt (fun t => segment c d (t,p.2)) (d p.2) p.1 := by
    have hh := ((hasDerivAt_id p.1).smul_const (d p.2)).const_add (c p.2)
    rw [one_smul] at hh
    exact hh
  have HH := h.hasFDerivAt.comp_hasDerivAt p.1 hd
  rw [(hasDerivAt hg).unique HH,wirtinger_apply,Finset.sum_apply]
  rfl
omit [Fintype I] [DecidableEq I] in
theorem signed_small (hU : Tendsto U l atTop)
    (h : ∀ i, JetRate l U x 0 k b (fun z => d z i)) (j : I ⊕ I) :
    JetRate l U x 0 k b (signed d j) := by
  cases j with
  | inl i => exact h i
  | inr i => exact (h i).linear hU Complex.conjCLE.toContinuousLinearMap
omit [Fintype I] [DecidableEq I] in
theorem signed_smooth (h : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ k (fun z => d z i) (x p))
    (j : I ⊕ I) : Smooth l x k (constantAlong (signed d j)) := by
  have he : ∀ᶠ p in l, ContDiffAt ℝ k (signed d j) (x p) := by
    cases j with
    | inl i => exact h i
    | inr i => exact (h i).mono fun p hp => Complex.conjCLE.contDiff.contDiffAt.comp _ hp
  filter_upwards [tendsto_fst.eventually he] with p hp
  exact hp.comp (sample x p) contDiffAt_snd
/-- The independent derivatives on the trial tube that are used
in the finite Taylor comparison. -/
public structure Trial (f : X → (I → ℂ) → ℂ) (c d : X → I → ℂ)
    (l : Filter ι) (U : ι → ℝ) (x : ι → X) (k N : ℕ) : Prop where
  smooth : ∀ w, w.length < N → Smooth l x (k+1) (along f c d w)
  diff : ∀ w, w.length < N → ∀ᶠ i in zone l, ∀ᶠ p in 𝓝 (sample x i),
    DifferentiableAt ℝ (partialWord f w p.2) (segment c d p)
  top : ∀ w, w.length = N → Bounds l U x k 0 (along f c d w)
theorem Trial.data (h : Trial f c d l U x k N) (hU : Tendsto U l atTop)
    (hs : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ (↑(k+1)) (fun z => d z i) (x p))
    (hd : ∀ i, JetRate l U x 0 k b (fun z => d z i)) :
    Data (along f c d) (signed d) l U x k N b where
  smooth := h.smooth
  directions := signed_smooth hs
  derivative w hw := by
    filter_upwards [h.diff w hw,(h.smooth w hw).near] with i h₁ h₂
    filter_upwards [h₁,h₂] with p h₁ h₂
    exact along_derivative w p h₁ h₂
  last := h.top
  small := signed_small hU hd
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.ComplexWords
section -- module Hilbert16.Flags.Perturbed
noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open TrialSegment JetRate
variable {ι I R : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {κ a b : ℝ} {k N : ℕ} {J : Matrix I I R}
  {B : I → List I → Series 1 R} {r : R → X → ℂ} {Z : X → ℂ}
  {F : I → X → (I → ℂ) → ℂ} {c d : X → I → ℂ}
public structure Perturbation (l : Filter ι) (U : ι → ℝ) (x : ι → X)
    (r : R → X → ℂ) (Z : X → ℂ) (J : Matrix I I R) (B : I → List I → Series 1 R)
    (κ a b : ℝ) (k N : ℕ) (F : I → X → (I → ℂ) → ℂ) (c d : X → I → ℂ) : Prop where
  order : 1 < N
  accuracy : a ≤ N*b
  positive : 0 < b
  trial : ∀ i, Trial (F i) c d l U x k N
  smooth : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ (↑(k+1)) (fun z => d z i) (x p)
  small : ∀ i, JetRate l U x 0 k b (fun z => d z i)
  endpoint : ∀ i, JetRate l U x 0 k a (fun z => F i z (c z + d z))
  discarded : ∀ i w, w ∈ lost (Embedding.inl : I ↪ I ⊕ I) N →
    JetRate l U x 0 k a (scaled (along (F i) c d) w)
  retained : ∀ i w, w ∈ short I N → JetRate l U x 0 k a
    (scaled (along (F i) c d) (w.map Sum.inl) - S.modelCoeff r Z κ J B i w)
include hU in
theorem perturbed_residual (h : S.Perturbation l U x r Z J B κ a b k N F c d) (i : I) :
    JetRate l U x 0 k a (S.physicalModel r Z κ J B (short I N) (fun j z => d z j) i) := by
  let e : I ↪ I ⊕ I := Embedding.inl
  have hd := (h.trial i).data hU h.smooth h.small
  have hr := hd.project hU h.positive.le h.accuracy e (S.modelCoeff r Z κ J B i)
    (h.discarded i) (h.retained i)
  have he : cut 1 (along (F i) c d []) = fun z => F i z (c z+d z) := by
    funext z
    simp [cut,along,partialWord,TrialSegment.segment]
  rw [he] at hr
  let G := JetRate.grade l U hU x 0 k
  have H := G.sub (h.endpoint i) hr
  rw [sub_sub_cancel] at H
  rw [physicalModel_eq _ _ _ _ _ _ _ _ h.order]
  exact H
/-- Proposition 7.44 in terms of independent finite Taylor jets
on the segment. The canonical coefficients do not depend on
the order, exponent ceiling, or target accuracy. -/
theorem perturbed_root (hφ : ∀ u, toBand l x (r u) = φ u)
    (h : S.Regular B) (hJ : IsUnit J.det) (hW : S.budget I κ ⊆ short I N) (ha : a ≤ κ)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B (short I N))
    (hp : S.Perturbation l U x r Z J B κ a b k N F c d) (i : I) :
    JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (S.implicitRoot J B i)) :=
  S.compare_physical hU r Z hφ h hW hJ hc hp.positive ha
    (fun j => (hp.small j).weaken hp.positive.le) (fun j => (hp.small j).value)
    (S.perturbed_residual hU hp) i
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.Perturbed
section -- module Hilbert16.Flags.RootTransition
noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open TrialSegment JetRate
variable {ι I R : Type} {X : Type} [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable (r : R → X → ℂ) (Z : X → ℂ) (J : Matrix I I R)
  (B : I → List I → Series 1 R) (κ : ℝ)
public def waveCoeff (i : I) (p : Exponent 1) (w : List I) : X → ℂ :=
  (if p = 0 then linear (fun j => r (J i j)) w else 0) + r ((B i w).coeff p)
theorem modelCoeff_eq (hκ : 0 < κ) (i : I) (w : List I) :
    S.modelCoeff r Z κ J B i w =
      ∑ p ∈ S.below κ, waveCoeff r J B i p w * character Z (.ofAdd p) := by
  have h₀ : (0 : Exponent 1) ∈ S.below κ := S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩
  simp [modelCoeff,physical,waveCoeff,add_mul,Finset.sum_add_distrib,ite_mul,h₀]
theorem physicalModel_waves (hκ : 0 < κ) {N : ℕ} (hN : 1 < N) (D : I → X → ℂ) (i : I) :
    S.physicalModel r Z κ J B (short I N) D i =
      ∑ p ∈ S.below κ, (∑ w ∈ short I N, waveCoeff r J B i p w * (w.map D).prod) *
        character Z (.ofAdd p) := by
  rw [S.physicalModel_eq _ _ _ _ _ _ _ hN]
  simp only [S.modelCoeff_eq _ _ _ _ _ hκ, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.sum_congr rfl fun w _ => mul_right_comm _ _ _
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {a b : ℝ} {k N : ℕ}
  {K : I → Exponent 1 → X → (I → ℂ) → ℂ} {c d : X → I → ℂ}
public def taylorCoeff (f : X → (I → ℂ) → ℂ) (c : X → I → ℂ) (w : List (I ⊕ I)) : X → ℂ :=
  fun z => (w.length.factorial : ℂ)⁻¹ * partialWord f w z (c z)
omit [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scaled_eq (f : X → (I → ℂ) → ℂ) (w : List (I ⊕ I)) :
    scaled (along f c d) w = taylorCoeff f c w := by
  funext z
  simp [scaled,taylorCoeff,along,TrialSegment.segment]
/-- Independent finite data from (7.17). Index zero is the
next-band equation. Absent indices are padded by zero. -/
public structure TransitionJets (l : Filter ι) (U : ι → ℝ) (x : ι → X) (a b : ℝ) (k N : ℕ)
    (K : I → Exponent 1 → X → (I → ℂ) → ℂ) (c d : X → I → ℂ) : Prop where
  order : 1 < N
  accuracy : a ≤ N*b
  positive : 0 < b
  smooth : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ (↑(k+1)) (fun z => d z i) (x p)
  small : ∀ i, JetRate l U x 0 k b (fun z => d z i)
  trial : ∀ i p, p ∈ S.below κ → Trial (K i p) c d l U x k N
  endpoint : ∀ i, JetRate l U x 0 k a
    (∑ p ∈ S.below κ, (fun z => K i p z (c z+d z)) * character Z (.ofAdd p))
  discarded : ∀ i p, p ∈ S.below κ → ∀ w ∈ lost (Embedding.inl : I ↪ I ⊕ I) N,
    JetRate l U x 0 k a (taylorCoeff (K i p) c w)
variable {r Z J B κ}
theorem transition_residual (hκ : 0 < κ)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B (short I N))
    (hp : S.TransitionJets Z κ l U x a b k N K c d)
    (he : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N,
      JetRate l U x 0 k a (taylorCoeff (K i p) c (w.map Sum.inl) - waveCoeff r J B i p w))
    (i : I) :
    JetRate l U x 0 k a (S.physicalModel r Z κ J B (short I N) (fun j z => d z j) i) := by
  let e : I ↪ I ⊕ I := Embedding.inl
  let G := JetRate.grade l U hU x 0 k
  let D := fun j z => d z j
  let T := fun p => ∑ w ∈ short I N, waveCoeff r J B i p w * (w.map D).prod
  let Y := fun p z => K i p z (c z + d z)
  have H (p) (hmem : p ∈ S.below κ) :
      G.holds a (Y p * character Z (.ofAdd p) - T p * character Z (.ofAdd p)) := by
    have hdata := (hp.trial i p hmem).data hU hp.smooth hp.small
    have hproj := hdata.project hU hp.positive.le hp.accuracy e (waveCoeff r J B i p)
      (fun w hw => by rw [scaled_eq]; exact hp.discarded i p hmem w hw)
      (fun w hw => by rw [scaled_eq]; exact he i p hmem w hw)
    have hh : cut 1 (along (K i p) c d []) = Y p := by
      funext z
      simp [Y,cut,along,partialWord,TrialSegment.segment]
    rw [hh] at hproj
    have hpos : 0 ≤ p.head := le_of_not_gt fun hlt =>
      (S.nonneg (S.mem_below.mp hmem).1).not_gt (Exponent.head_lt_head.mp hlt)
    have hχ := (bandGrade_iff hU).mp (hc.monomial p)
    rw [← sub_mul]
    exact G.right hproj (hχ.weaken hpos)
  have hh := G.sum H
  rw [Finset.sum_sub_distrib] at hh
  have ht := G.sub (hp.endpoint i) hh
  dsimp only [Y] at ht
  rw [sub_sub_cancel] at ht
  rw [S.physicalModel_waves _ _ _ _ _ hκ hp.order]
  exact ht
theorem transition_root (hφ : ∀ u, toBand l x (r u) = φ u)
    (h : S.Regular B) (hJ : IsUnit J.det) (hW : S.budget I κ ⊆ short I N)
    (hκ : 0 < κ) (ha : a ≤ κ)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B (short I N))
    (hp : S.TransitionJets Z κ l U x a b k N K c d)
    (he : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N,
      JetRate l U x 0 k a (taylorCoeff (K i p) c (w.map Sum.inl) - waveCoeff r J B i p w))
    (i : I) :
    JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (S.implicitRoot J B i)) :=
  S.compare_physical hU r Z hφ h hW hJ hc hp.positive ha
    (fun j => (hp.small j).weaken hp.positive.le) (fun j => (hp.small j).value)
    (S.transition_residual hU hκ hc hp he) i
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.RootTransition
section -- module Hilbert16.Flags.CoefficientRoot
noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open TrialSegment JetRate
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
  (C : I → Exponent 1 → List I → R)
public def jac : Matrix I I R := fun i j => C i 0 [j]
public def coefficients (i : I) (w : List I) : Series 1 R := by
  classical
  refine Series.ofCoeff (fun p => if p ∈ S.M then
    C i p w - (if p = 0 then linear (jac C i) w else 0) else 0) (S.tree.mono ?_)
  intro p hp
  by_contra h
  change p ∉ S.M at h
  exact hp (by simp [h])
theorem coefficients_on (i : I) (w : List I) : S.On (S.coefficients C i w) := by
  classical
  intro p hp
  by_contra h
  change p ∉ S.M at h
  apply hp
  change (if p ∈ S.M then _ else 0) = 0
  simp [h]
theorem coeff_coefficients (i : I) (w : List I) {p : Exponent 1} (hp : p ∈ S.M) :
    (S.coefficients C i w).coeff p =
      C i p w - (if p = 0 then linear (jac C i) w else 0) := by
  classical
  change (if p ∈ S.M then _ else 0) = _
  rw [if_pos hp]
theorem coefficients_regular (h₀ : ∀ i, C i 0 [] = 0) : S.Regular (S.coefficients C) where
  supports := S.coefficients_on C
  constant i := by simp [S.coeff_coefficients C i [] S.M.zero_mem,h₀,TrialSegment.linear]
  linear i j := by simp [S.coeff_coefficients C i [j] S.M.zero_mem,TrialSegment.linear,jac]
public def correction : I → Series 1 R := S.implicitRoot (jac C) (S.coefficients C)
theorem correction_increment (i : I) : S.Increment (S.correction C i) :=
  S.implicitRoot_increment _ _ _
theorem correction_solves (h₀ : ∀ i, C i 0 [] = 0) (hJ : IsUnit (jac C).det) :
    S.Equation (jac C) (S.coefficients C) (S.correction C) :=
  S.implicitRoot_eq _ _ hJ (S.coefficients_regular C h₀)
theorem coefficients_mem (H : Subring R) {κ : ℝ} {N : ℕ} (hκ : 0 < κ) (hN : 1 < N)
    (h : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N, C i p w ∈ H) :
    (∀ i j, jac C i j ∈ H) ∧
      (∀ i w, w ∈ short I N → ∀ p ∈ S.below κ, (S.coefficients C i w).coeff p ∈ H) := by
  have hj (i j) : jac C i j ∈ H :=
    h i 0 (S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩) [j] (mem_short.mpr hN)
  refine ⟨hj,fun i w hw p hp => ?_⟩
  rw [S.coeff_coefficients C i w (S.mem_below.mp hp).1]
  apply H.sub_mem (h i p hp w hw)
  split
  · apply H.sum_mem
    intro j _
    split
    · exact hj i j
    · exact H.zero_mem
  · exact H.zero_mem
variable {ι : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {r : R → X → ℂ} (hr : ∀ u, toBand l x (r u) = φ u)
  {κ a b : ℝ} {k N : ℕ} {Z : X → ℂ}
  {K : I → Exponent 1 → X → (I → ℂ) → ℂ} {c d : X → I → ℂ}
include hr
omit [NormedSpace ℝ X] in
theorem wave_of_coefficients (i : I) (p : Exponent 1) (hp : p ∈ S.M) (w : List I) :
    toBand l x (waveCoeff r (jac C) (S.coefficients C) i p w) = φ (C i p w) := by
  have hl : toBand l x (linear (fun j => r (jac C i j)) w) = φ (linear (jac C i) w) := by
    simp only [TrialSegment.linear,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [hr]
  rw [waveCoeff,map_add,hr,S.coeff_coefficients C i w hp,map_sub]
  split <;> simp [hl]
include hU
/-- The finite-jet comparison from the array of independent
Taylor coefficients. The finite order can always be chosen by
`TrialSegment.choose_order`. -/
theorem coefficient_root (h₀ : ∀ i, C i 0 [] = 0) (hJ : IsUnit (jac C).det)
    (hW : S.budget I κ ⊆ short I N) (hκ : 0 < κ) (ha : a ≤ κ)
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i)
    (hp : S.TransitionJets Z κ l U x a b k N K c d)
    (hi : ∀ i j, JetRate l U x 0 k 0 (r ((jac C)⁻¹ i j)))
    (hc : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N, JetRate l U x 0 k 0 (r (C i p w)))
    (ht : ∀ i p, p ∈ S.below κ → ∀ w ∈ short I N,
      JetRate l U x 0 k a (taylorCoeff (K i p) c (w.map Sum.inl) - r (C i p w))) (i : I) :
    JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (S.correction C i)) := by
  let G := bandGrade hU x 0 k
  obtain ⟨h₁,h₂⟩ := S.coefficients_mem C (G.slow φ) hκ hp.order
    (fun i p h₁ w h₂ => ⟨_,hr _,hc i p h₁ w h₂⟩)
  have hb : S.Bounds G φ (frozen l x Z) κ (jac C) (S.coefficients C) (short I N) :=
    ⟨frozen_bound hU hz he,h₁,fun i j => ⟨_,hr _,hi i j⟩,h₂⟩
  refine S.transition_root hU hr (S.coefficients_regular C h₀) hJ hW hκ ha hb hp ?_ i
  intro j p hm w hw
  apply (ht j p hm w hw).congr
  apply toBand_eq.mp
  rw [map_sub,map_sub,hr,S.wave_of_coefficients C hr j p (S.mem_below.mp hm).1 w]
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.CoefficientRoot
section -- module Hilbert16.Flags.ComposeValue
noncomputable section
namespace Hilbert16.Flags.Spectrum
open Exponent FiniteSeries
variable {R T I : Type} [CommRing R] [CommRing T] [Fintype I]
  (S : Spectrum 1) (B : List I → Series 1 R) (X : I → Series 1 R)
  (κ : ℝ) (W : Finset (List I))
public def substituted : FiniteSeries 1 R :=
  ∑ w ∈ W, cut (S.below κ) (B w) * (w.map (fun j => cut (S.below κ) (X j))).prod
omit [Fintype I] in
theorem toSeries_substituted :
    toSeries 1 R (S.substituted B X κ W) = S.polynomial κ W B X := by
  simp only [substituted,map_sum,map_mul,toSeries_cut,map_list_prod,List.map_map,
    Function.comp_def,polynomial,term_eq,truncate]
public def excess : FiniteSeries 1 R := S.substituted B X κ W - cut (S.below κ) (S.evaluate B X)
variable {κ W}
theorem excess_lower (hb : ∀ w, S.On (B w)) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W) {a : Exponent 1} (ha : a ∈ (S.excess B X κ W).coeff.support) :
    κ ≤ head a := by
  by_contra! he
  apply Finsupp.mem_support_iff.mp ha
  rw [← coeff_toSeries,excess,map_sub,toSeries_substituted,toSeries_cut,Series.coeff_sub,
    S.coeff_polynomial hb hx hw he,← truncate,S.coeff_truncate (S.evaluate_on B X) he,sub_self]
omit [Fintype I] in
theorem polynomial_mem (H : Subring R)
    (hb : ∀ w ∈ W, ∀ a ∈ S.below κ, (B w).coeff a ∈ H)
    (hx : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ H) :
    S.polynomial κ W B X ∈ Series.overSub 1 H :=
  (Series.overSub 1 H).sum_mem fun w hw =>
    term_mem_over H (Series.clip_mem_over _ _ _ (hb w hw)) (fun i => Series.clip_mem_over _ _ _ (hx i)) w
theorem excess_mem (H : Subring R) (hb : ∀ w, S.On (B w)) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W)
    (hb' : ∀ w ∈ W, ∀ a ∈ S.below κ, (B w).coeff a ∈ H)
    (hx' : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ H) (a : Exponent 1) :
    (S.excess B X κ W).coeff a ∈ H := by
  rw [← coeff_toSeries,excess,map_sub,toSeries_substituted,toSeries_cut,Series.coeff_sub]
  have hp := S.polynomial_mem B X H hb' hx'
  refine H.sub_mem (hp a) (Series.clip_mem_over H _ _ (fun t ht => ?_) a)
  rw [← S.coeff_polynomial hb hx hw (S.mem_below.mp ht).2]
  exact hp t
variable (φ : R →+* T) (χ : Multiplicative (Exponent 1) →* T)
theorem evaluate_excess :
    FiniteSeries.evaluate φ χ (S.excess B X κ W) =
      (∑ w ∈ W, S.value φ χ κ (B w) * (w.map (fun j => S.value φ χ κ (X j))).prod) -
        S.value φ χ κ (S.evaluate B X) := by
  simp only [excess,substituted,value,map_sub,map_sum,map_mul,map_list_prod,List.map_map,
    Function.comp_def]
theorem subst_bound (G : Grade T) (hb : ∀ w, S.On (B w)) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W) (hχ : ∀ p, G.holds (head p) (χ (.ofAdd p)))
    (hb' : ∀ w ∈ W, ∀ a ∈ S.below κ, (B w).coeff a ∈ G.slow φ)
    (hx' : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ G.slow φ) :
    G.holds κ ((∑ w ∈ W, S.value φ χ κ (B w) * (w.map (fun j => S.value φ χ κ (X j))).prod) -
      S.value φ χ κ (S.evaluate B X)) := by
  rw [← S.evaluate_excess B X,FiniteSeries.evaluate_sum]
  exact G.sum fun p hp => G.weaken (G.left (S.excess_mem B X _ hb hx hw hb' hx' p) (hχ p))
    (S.excess_lower B X hb hx hw hp)
public def compose (C : List I → R) (X : I → Series 1 R) : Series 1 R :=
  S.evaluate (fun w => Series.single 0 (C w)) X
theorem compose_zero (C : List I → R) (hx : ∀ j, S.Increment (X j)) :
    (S.compose C X).coeff 0 = C [] := by
  rw [compose,S.coeff_evaluate_zero (fun w => S.on_single (C w)) hx]
  simp
theorem compose_coeff (C : List I → R) (a : Exponent 1) :
    (S.compose C X).coeff a = ∑ w ∈ S.words I a, C w * ((w.map X).prod).coeff a := by
  simp only [compose,coeff_evaluate,term_eq,Series.coeff_single_mul,sub_zero]
theorem value_single (hκ : 0 < κ) (c : R) : S.value φ χ κ (Series.single 0 c) = φ c := by
  rw [value_eq,Finset.sum_eq_single 0]
  · simp
  · intro a _ ha
    simp [ha]
  · exact fun h => (h (S.mem_below.mpr ⟨S.M.zero_mem,hκ⟩)).elim
theorem compose_bound (G : Grade T) (C : List I → R) (hx : ∀ j, S.Increment (X j))
    (hw : S.budget I κ ⊆ W) (hκ : 0 < κ) (hχ : ∀ p, G.holds (head p) (χ (.ofAdd p)))
    (hc : ∀ w ∈ W, C w ∈ G.slow φ) (hx' : ∀ i, ∀ a ∈ S.below κ, (X i).coeff a ∈ G.slow φ) :
    G.holds κ ((∑ w ∈ W, φ (C w) * (w.map (fun j => S.value φ χ κ (X j))).prod) -
      S.value φ χ κ (S.compose C X)) := by
  have h := S.subst_bound (fun w => Series.single 0 (C w)) X φ χ G
    (fun w => S.on_single (C w)) hx hw hχ
    (fun w hw a _ => Series.single_mem_over (G.slow φ) 0 (hc w hw) a) hx'
  simpa only [S.value_single φ χ hκ,compose] using h
end Hilbert16.Flags.Spectrum
end
end -- module Hilbert16.Flags.ComposeValue
section -- module Hilbert16.Flags.TreeSubstitution
noncomputable section
open Set
namespace Hilbert16.Flags
open Exponent
variable {n : ℕ} {I R : Type} [Fintype I] [CommRing R]
theorem Spectrum.exists_common (X : I → Series n R) (h : ∀ i, (X i).Positive) :
    ∃ S : Spectrum n, ∀ i, S.Increment (X i) := by
  let U := ⋃ i, (X i).support
  have hs : TreeSupport U := by
    simpa [U] using TreeSupport.biUnion finite_univ (fun i _ => (X i).tree)
  have hp (a) (ha : a ∈ U) : 0 ≤ a := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact ((h i).pos hi).le
  refine ⟨Spectrum.generate U hs hp,fun i => ⟨?_,h i⟩⟩
  exact fun _ ha => AddSubmonoid.subset_closure (mem_iUnion_of_mem i ha)
namespace Series
theorem nonnegative_iff_children (x : Series (n+1) R) :
    x.Nonnegative ↔ (∀ b < 0, x.child b = 0) ∧ (x.child 0).Nonnegative := by
  refine ⟨fun h => ⟨fun _ hb => h.negative_child hb,h.zero_child⟩,?_⟩
  rintro ⟨h₁,h₂⟩ a ha
  have he : x.coeff a = (x.child (head a)).coeff (tail a) := by simp
  rw [he]
  rcases Exponent.lt_iff.mp ha with hh | ⟨hh,ht⟩
  · rw [h₁ _ hh,coeff_zero]
  · rw [hh,head_zero]
    exact h₂ _ ht
public def increments (x : Series (n+1) R) : Series 1 (Series n R) :=
  x.outer - single 0 (x.child 0)
theorem Nonnegative.increments_pos {x : Series (n+1) R} (h : x.Nonnegative) :
    x.increments.Positive := by
  intro a ha
  rw [increments,coeff_sub,coeff_outer,coeff_single]
  rcases ha.eq_or_lt with rfl | hlt
  · simp
  · rw [if_neg hlt.ne,h.negative_child (head_lt_head.mpr hlt),sub_zero]
public def current (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) : Spectrum 1 :=
  (Spectrum.exists_common (fun i => (X i).increments) (fun i => (h i).increments_pos)).choose
theorem current_inc (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (i : I) :
    (current X h).Increment (X i).increments :=
  (Spectrum.exists_common (fun i => (X i).increments) (fun i => (h i).increments_pos)).choose_spec i
variable {A : Type} (jet : A → List I → A) (ordinary : A → R)
public def treeApply : {n : ℕ} → (X : I → Series n R) → (∀ i, (X i).Nonnegative) → A → Series n R
  | 0, _, _, f => single 0 (ordinary f)
  | _+1, X, h, f => flatten ((current X h).compose
      (fun w => treeApply (fun i => (X i).child 0) (fun i => (h i).zero_child) (jet f w))
      (fun i => (X i).increments))
theorem treeApply_succ (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (f : A)
    (S : Spectrum 1) (hs : ∀ i, S.Increment (X i).increments) :
    (treeApply jet ordinary X h f).outer = S.compose
      (fun w => treeApply jet ordinary (fun i => (X i).child 0)
        (fun i => (h i).zero_child) (jet f w)) (fun i => (X i).increments) := by
  rw [treeApply,outer_flatten]
  exact (current X h).evaluate_independent S (fun _ => (current X h).on_single _)
    (current_inc X h) (fun _ => S.on_single _) hs
theorem treeApply_child (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (f : A)
    (S : Spectrum 1) (hs : ∀ i, S.Increment (X i).increments) (a : ℝ) :
    (treeApply jet ordinary X h f).child a = ∑ w ∈ S.words I (rate a),
      treeApply jet ordinary (fun i => (X i).child 0) (fun i => (h i).zero_child) (jet f w) *
        ((w.map (fun i => (X i).increments)).prod).coeff (rate a) := by
  change (treeApply jet ordinary X h f).outer.coeff (rate a) = _
  rw [treeApply_succ jet ordinary X h f S hs,Spectrum.compose_coeff]
theorem treeApply_child_zero (X : I → Series (n+1) R) (h : ∀ i, (X i).Nonnegative) (f : A) :
    (treeApply jet ordinary X h f).child 0 =
      treeApply jet ordinary (fun i => (X i).child 0) (fun i => (h i).zero_child) (jet f []) := by
  change (treeApply jet ordinary X h f).outer.coeff 0 = _
  rw [treeApply_succ jet ordinary X h f _ (current_inc X h),
    Spectrum.compose_zero _ _ _ (current_inc X h)]
theorem treeApply_nonnegative (X : I → Series n R) (h : ∀ i, (X i).Nonnegative) (f : A) :
    (treeApply jet ordinary X h f).Nonnegative := by
  induction n generalizing f with
  | zero =>
    intro a ha
    exact (ha.ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    apply (nonnegative_iff_children _).mpr
    refine ⟨fun b hb => ?_,?_⟩
    · change (treeApply jet ordinary X h f).outer.coeff (rate b) = 0
      rw [treeApply_succ jet ordinary X h f _ (current_inc X h)]
      exact (current X h).on_nonnegative ((current X h).evaluate_on _ _) _ (head_lt_head.mp hb)
    · rw [treeApply_child_zero]
      exact ih _ _ _
theorem treeApply_coeff_zero (X : I → Series n R) (h : ∀ i, (X i).Nonnegative) (f : A)
    (he : ∀ g, jet g [] = g) : (treeApply jet ordinary X h f).coeff 0 = ordinary f := by
  induction n with
  | zero => simp [treeApply]
  | succ n ih =>
    rw [← cons_zero (n := n),← coeff_child,treeApply_child_zero,he]
    exact ih _ _
end Series
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.TreeSubstitution
section -- module Hilbert16.Flags.OperationArray
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer.Tree
open Flags Exponent Generated
variable {n q : ℕ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Type} [CommRing R] (φ : Read J R)
theorem formal_nonnegative {D : Tree n Y q} (hl : D.Legal J) (hd : D.Clean) :
    (D.formal φ).Nonnegative := by
  induction q with
  | zero => exact fun a h => (h.ne (Subsingleton.elim _ _)).elim
  | succ q ih =>
    rw [Series.nonnegative_iff_children,formal_child φ hl 0]
    refine ⟨fun t ht => ?_,ih (hl.unroll.2 0) hd.2⟩
    rw [formal_child φ hl t,hl.unroll.1 t (fun h => ht.not_ge (hd.1 h)),formal_zero]
theorem formal_lift {D : Tree n Y q} (hl : D.Legal J) :
    (D.lift.formal φ).outer = Series.single 0 (D.formal φ) := by
  refine Series.ext fun e => ?_
  rw [Series.coeff_outer,formal_child φ hl.lift,Series.coeff_single]
  by_cases he : e = 0
  · simp [he,lift,next]
  have ht : head e ≠ 0 := fun h => he (by rw [← rate_head e,h,rate_zero])
  simp [he,lift,next,ht]
theorem formal_increment {D : Tree n Y (q+1)} (hl : D.Legal J) :
    (D.increment.formal φ).outer = (D.formal φ).increments := by
  refine Series.ext fun e => ?_
  rw [Series.coeff_outer,formal_child φ hl.increment,Series.increments,Series.coeff_sub,
    Series.coeff_outer,formal_child φ hl,Series.coeff_single]
  by_cases he : e = 0
  · simp [he,increment,next,formal_child φ hl]
  have ht : head e ≠ 0 := fun h => he (by rw [← rate_head e,h,rate_zero])
  simp [he,increment,next,ht]
theorem formal_mixed {D : I → Tree n Y (q+1)} {C : Tree n Y q}
    (hl : ∀ j, (D j).Legal J) (hC : C.Legal J) (w : List I) :
    ((mixed D C w).formal φ).outer =
      Spectrum.term (Series.single 0 (C.formal φ)) (fun i => ((D i).formal φ).increments) w := by
  induction w with
  | nil => exact formal_lift φ hC
  | cons i w ih =>
    rw [mixed,formal_product φ (hl i).increment (legal_mixed D hl hC w),Series.outer_mul,
      formal_increment φ (hl i),ih,Spectrum.term]
variable [Fintype I] [DecidableEq I]
theorem formal_terms {D : I → Tree n Y (q+1)} {H : List I → Tree n Y q}
    (hd : ∀ i, (D i).Clean) (hl : ∀ i, (D i).Legal J) (hH : ∀ w, (H w).Legal J)
    (V : Point n Y → ℂ) (S : Spectrum 1) (hS : ∀ i, S.Increment ((D i).formal φ).increments) :
    (((local_terms D H hd).collect V).formal φ).outer =
      S.compose (fun w => (H w).formal φ) (fun i => ((D i).formal φ).increments) := by
  let h := local_terms D H hd
  have hk (w) : (terms D H w).Legal J := legal_mixed D hl (hH w) w
  refine Series.ext fun a => ?_
  let W := h.index (head a) ∪ S.words I a
  rw [Series.coeff_outer,formal_child φ (h.legal_collect hk)]
  change (sum (h.index (head a)) (fun w => (terms D H w).next (head a))).formal φ = _
  rw [formal_sum φ _ (fun w _ => (hk w).unroll.2 _),Spectrum.compose,
    S.coeff_evaluate_of_subset (fun _ => S.on_single _) hS a W Finset.subset_union_right,Series.coeff_sum]
  have he (w) : (Spectrum.term (Series.single 0 ((H w).formal φ))
      (fun i => ((D i).formal φ).increments) w).coeff a = ((terms D H w).next (head a)).formal φ := by
    rw [← formal_mixed φ hl (hH w),Series.coeff_outer]
    exact formal_child φ (hk w) _
  simp_rw [he]
  refine Finset.sum_subset Finset.subset_union_left fun w _ hn => ?_
  rw [(hk w).unroll.1 _ (fun hm => hn ((h.mem_index _ _).mpr ⟨_,hm,le_rfl⟩)),formal_zero]
theorem formal_operation {D : I → Tree n Y q} {F : (I → ℂ) → ℂ} {U : Set (I → ℂ)}
    (hl : ∀ i, (D i).Legal J) (hd : ∀ i, (D i).Clean) (ht : MapsTo (tipFeed D) J U)
    (ha : AnalyticOnNhd ℂ F U) :
    (operation D hd F).formal φ =
      Series.treeApply divided (fun H => φ.map (H ∘ tipFeed D)) (fun i => (D i).formal φ)
        (fun i => formal_nonnegative φ (hl i) (hd i)) F := by
  induction q generalizing F with
  | zero => exact formal_tip φ ((legal_operation D hd F hl ht ha) true)
  | succ q ih =>
    let X := fun i => (D i).formal φ
    have hx (i) : (X i).Nonnegative := formal_nonnegative φ (hl i) (hd i)
    let S := Series.current X hx
    have hs := Series.current_inc X hx
    let G := fun w => operation (centers D) (fun i => (hd i).2) (divided F w)
    have hg (w) : (G w).Legal J := legal_operation _ _ _ (fun i => (hl i).unroll.2 _) ht (analytic_divided ha w)
    have he (w) : (G w).formal φ = Series.treeApply divided (fun H => φ.map (H ∘ tipFeed D))
        (fun i => (X i).child 0) (fun i => (hx i).zero_child) (divided F w) := by
      have h₀ : (fun i => (X i).child 0) = fun i => (centers D i).formal φ :=
        funext fun i => formal_child φ (hl i) 0
      simp only [h₀]
      exact ih (fun i => (hl i).unroll.2 0) (fun i => (hd i).2) ht (analytic_divided ha w)
    apply (Series.parentEquiv q R).injective
    change (((local_terms D G hd).collect (F ∘ feed D)).formal φ).outer =
      (Series.treeApply divided (fun H => φ.map (H ∘ tipFeed D)) X hx F).outer
    rw [formal_terms φ hd hl hg _ S hs,Series.treeApply_succ _ _ X hx F S hs]
    simp only [he]
    rfl
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.OperationArray
section -- module Hilbert16.Flags.CertifiedOperation
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I]
public def CompactAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (S : Set (I → ℂ))
    (D : I → Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.CompactFeed ord S D h
variable {L} {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {S : Set (I → ℂ)}
  {A : ℝ} {D : I → Tree n Y q} {h : q ≤ n+1} {F : (I → ℂ) → ℂ}
theorem Certified.operation [DecidableEq I] (hf : ∀ i, L.Certified bg J (D i) h)
    (hd : ∀ i, (D i).Clean) (ht : MapsTo (Tree.tipFeed D) J S)
    (hc : ∀ᶠ A in atTop, L.CompactAll A bg J S D h) (hF : AnalyticOnNhd ℂ F S) :
    L.Certified bg J (Tree.operation D hd F) h := by
  have hl := fun i => (hf i).legal
  refine ⟨Tree.legal_operation D hd F hl ht hF,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (hf i).fits),hc] with A hf hc
  intro β m _ B U p T ord K hK
  exact T.fits_operation hK.subset hK.band hl hd (fun i => hf i T hK) ht (hc T hK) hF
theorem HoloAll.operation [DecidableEq I] {D : I → Tree n Y (n+1)}
    (hf : ∀ i, L.HoloAll A bg J (D i).root) (hd : ∀ i, (D i).Clean)
    (hc : L.CompactAll A bg J S D le_rfl) (hF : AnalyticOnNhd ℂ F S) :
    L.HoloAll A bg J (Tree.operation D hd F).root := by
  intro β m _ B U p T ord K hK
  obtain ⟨V,hv,_,he⟩ := (hc T hK).1
  change ∀ᶠ x in T.points 0 (T.annulus (Fin.last n)), Tree.feed D (T.point ord x) ∈ V at he
  rw [T.annulus_last] at he
  rw [Tree.operation_root]
  filter_upwards [he,eventually_all.mpr (fun i => hf i T hK)] with x hx hf
  exact (hF _ (hv hx)).comp_of_eq (AnalyticAt.pi hf) rfl
theorem holo_generated {P : Type} [Fintype P] (a : Generators (n+1) P I)
    {F : P → Space Y I ℂ → ℂ} (hf : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (F u) (y,0)) :
    ∀ᶠ A in atTop, L.HoloAll A bg J (Tree.generated le_rfl a F).root := by
  have hb := eventually_all.mpr fun j => eventually_buffers (extend le_rfl (a.step j))
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with A hb hA
  intro β m _ B U p T ord K hK
  rw [T.generated_eval]
  let χ := character (T.stack le_rfl)
  let R := a.inputs χ
  let i := Fin.last n
  have hr : Tendsto R (T.points 0 (T.zone i)) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => T.character_small le_rfl hA (a.pos j) (hb j) 0
  have hl : ∀ᶠ x in T.points 0 (T.zone i), AnalyticAt ℂ (fun w => R (x.1,w)) x.2 := by
    filter_upwards [eventually_all.mpr (fun j => T.character_hol le_rfl (a.step j) 0)] with x hx
    exact AnalyticAt.pi hx
  have ho := hK.band
  have he : ∀ u : P, ∀ᶠ x in T.points 0 (T.zone i),
      AnalyticAt ℂ (fun w => χ (.ofAdd (a.shift u)) (x.1,w) *
        F u (ord (x.1,w),R (x.1,w))) x.2 := by
    intro u
    have hz := T.zone_le (Fin.zero_le i) 0
    obtain ⟨C,hC⟩ := bounded_compact (fun y hy => hf y (hK.subset hy) u)
      ho.compact (ho.mem.filter_mono hz) hr
    filter_upwards [hC,ho.hol.filter_mono hz,hl,T.character_hol le_rfl (a.shift u) 0]
      with x hC ho hl hs
    exact hs.mul (hC.2.comp_of_eq (ho.prod hl) rfl)
  filter_upwards [eventually_all.mpr he] with x hx
  exact Finset.analyticAt_fun_sum _ (fun u _ => hx u)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CertifiedOperation
section -- module Hilbert16.Flags.Nearby
noncomputable section
open Function Filter Asymptotics Set Topology
open scoped Classical
namespace Hilbert16.Flags
variable {α : Type} [TopologicalSpace α] {f : Frame α} {l k : Filter α}
  {x y d : α → ℝ} {n : ℕ}
public structure Nearby (f : Frame α) (l k : Filter α) : Prop where
  le : k ≤ l.bind 𝓝
  continuous : ∀ x ∈ f.nodes, ∀ᶠ a in l, ContinuousAt x a
namespace Nearby
variable (h : Nearby f l k)
include h
lemma scale (hx : x ∈ f.scales) : ∀ᶠ a in l, ContinuousAt x a :=
  h.continuous x (Finset.mem_union_left _ hx)
lemma logScale (hf : f.Valid l) (hx : x ∈ f.scales) : ∀ᶠ a in l, ContinuousAt (log x) a := by
  filter_upwards [h.scale hx,(hf.scales.grows _ hx).eventually_gt_atTop 0] with a ha hz
  exact ha.log hz.ne'
lemma strict (hx : ∀ᶠ a in l, ContinuousAt x a) (hy : ∀ᶠ a in l, ContinuousAt y a)
    (he : ∀ᶠ a in l, x a < y a) : ∀ᶠ a in k, x a < y a := by
  refine h.le (eventually_bind.mpr ?_)
  filter_upwards [hx,hy,he] with a hx hy he
  exact hx.eventually_lt hy he
lemma grows (hx : ∀ᶠ a in l, ContinuousAt x a) (hg : Tendsto x l atTop) :
    Tendsto x k atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  exact (h.strict (Eventually.of_forall fun _ => continuousAt_const) hx
    (hg.eventually_gt_atTop b)).mono fun _ ha => ha.le
lemma converges {E : Type} [TopologicalSpace E] {g : α → E} {b : E}
    (hc : ∀ᶠ a in l, ContinuousAt g a) (hg : Tendsto g l (𝓝 b)) : Tendsto g k (𝓝 b) := by
  intro s hs
  obtain ⟨t,ht,ho,hb⟩ := mem_nhds_iff.mp hs
  refine h.le (eventually_bind.mpr ?_)
  filter_upwards [hc,hg.eventually (ho.mem_nhds hb)] with a ha hga
  exact ha (mem_of_superset (ho.mem_nhds hga) ht)
lemma small (hx : ∀ᶠ a in l, ContinuousAt x a) (hy : ∀ᶠ a in l, ContinuousAt y a)
    (hg : Tendsto y l atTop) (he : x =o[l] y) : x =o[k] y := by
  refine (isLittleO_iff_tendsto' (((h.grows hy hg).eventually_gt_atTop 0).mono
    (fun _ ha hz => (ha.ne' hz).elim))).mpr (h.converges ?_ he.tendsto_div_nhds_zero)
  filter_upwards [hx,hy,hg.eventually_gt_atTop 0] with a hx hy ha
  exact hx.div hy ha.ne'
lemma smallScale (hf : f.Valid l) (hx : x ∈ f.scales) (hy : y ∈ f.scales)
    (he : x =o[l] y) : x =o[k] y :=
  h.small (h.scale hx) (h.scale hy) (hf.scales.grows _ hy) he
lemma below [k.NeBot] (hd : f.HeightOrder l) (hx : x ∈ f.scales) (hy : y ∈ f.scales) :
    Below l x y ↔ Below k x y := by
  have ha (j : ℕ) : ∀ᶠ a in l, ContinuousAt (Real.exp^[j] ∘ y) a :=
    (h.scale hy).mono fun _ ha => (Real.continuous_exp.iterate _).continuousAt.comp ha
  constructor
  · rintro ⟨j,hj⟩
    have he : ∀ᶠ a in l, x a < (Real.exp^[j+1] ∘ y) a := by
      filter_upwards [hj] with a hy
      rw [comp_apply,iterate_succ_apply']
      exact hy.trans_lt ((lt_add_one _).trans_le (Real.add_one_le_exp _))
    exact ⟨j+1,(h.strict (h.scale hx) (ha _) he).mono fun _ he => he.le⟩
  rintro ⟨j,hj⟩
  rcases hd x hx y hy j with he|he
  · exact he
  obtain ⟨a,ha,hb⟩ := (hj.and (h.strict (ha j) (h.scale hx) he)).exists
  exact (ha.not_gt hb).elim
lemma height [k.NeBot] (hd : f.HeightOrder l) (hx : x ∈ f.scales) (hy : y ∈ f.scales) :
    SameHeight l x y ↔ SameHeight k x y :=
  and_congr (h.below hd hx hy) (h.below hd hy hx)
theorem valid (hf : f.Valid l) : f.Valid k := by
  refine ⟨⟨fun x hx => h.grows (h.scale hx) (hf.scales.grows x hx),?_⟩,hf.dep,?_,?_⟩
  · intro x hx y hy hn
    exact (hf.scales.order x hx y hy hn).imp (h.smallScale hf hx hy) (h.smallScale hf hy hx)
  · intro z hz
    obtain ⟨b,hb⟩ := hf.ordinary _ hz
    exact ⟨b,h.converges (h.continuous _ (Finset.mem_union_right _ hz)) hb⟩
  intro z hz
  refine Submodule.span_mono ?_ (hf.triangular _ hz)
  rintro x ((⟨hx,he⟩|hx)|hx)
  · exact Or.inl (Or.inl ⟨hx,h.smallScale hf hx (hf.dep hz) he⟩)
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx
lemma affine (hx : x ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ)))) :
    ∀ᶠ a in l, ContinuousAt x a := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl|hx
    · exact Eventually.of_forall fun _ => continuousAt_const
    · exact h.continuous _ (Finset.mem_union_right _ hx)
  | zero => exact Eventually.of_forall fun _ => continuousAt_const
  | add x y _ _ hx hy => exact hx.mp (hy.mono fun _ h' h => h.add h')
  | smul c x _ hx => exact hx.mono fun _ h => h.const_smul c
variable [k.NeBot] (L : Layout f l n)
include L in
theorem saturated : f.Saturated k := by
  intro d hd x hx hb
  have hd' := L.valid.dep hd
  have hx' := (Finset.mem_sdiff.mp hx).1
  exact h.small (h.logScale L.valid hx') (h.logScale L.valid hd')
    (grows_log (L.valid.scales.grows _ hd'))
    (L.saturation _ hd _ hx ((h.height L.heights hd' hx').mpr hb))
public def equation (hd : d ∈ f.dependent) (e : Frame.Equation f l d) : Frame.Equation f k d where
  coeff := e.coeff
  background := e.background
  child := e.child
  positive := e.positive
  height := (h.height L.heights (L.valid.dep hd) e.child.2).mp e.height
  smaller := h.smallScale L.valid e.child.2 (L.valid.dep hd) e.smaller
  leading x hx hp hn := h.smallScale L.valid hx e.child.2 (e.leading _ hx hp hn)
  affine := e.affine
  converges := e.converges.imp fun _ ht => h.converges (h.affine e.affine) ht
  identity := e.identity
  remainder := by
    refine h.small ?_ (h.scale e.child.2) (L.valid.scales.grows _ e.child.2) e.remainder
    filter_upwards [h.logScale L.valid (L.valid.dep hd),h.scale e.child.2] with a ha hb
    exact ha.sub (hb.const_smul _)
public def layout (hd : f.Decided k) : Layout f k n where
  valid := h.valid L.valid
  saturation := h.saturated L
  heights := hd.heightOrder
  index := L.index
  order := by
    have ht i j (he : i < j) := h.smallScale L.valid (L.index i).2 (L.index j).2 ((L.order i j).mp he)
    refine fun i j => ⟨ht i j,fun he => ?_⟩
    have hn := not_littleO_self ((h.valid L.valid).scales.grows _ (L.index i).2)
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact hij
    · exact (hn he).elim
    · exact (hn (he.trans (ht _ _ hji))).elim
  eqn _ hz := h.equation L hz (L.eqn _ hz)
end Nearby
omit [TopologicalSpace α] in
theorem Frame.decided_ultra (f : Frame α) (u : Ultrafilter α) : f.Decided ↑u :=
  fun _ _ _ _ _ => Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_or_gt _ _)
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Nearby
section -- module Hilbert16.Flags.ChangeFilter
noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
variable {α β : Type} {l k : Filter α} {f : Frame α} {n : ℕ}
public structure SameRule (L : Layout f l n) (G : Layout f k n) : Prop where
  scale : L.scale = G.scale
  child : L.child = G.child
  coeff : L.coeff = G.coeff
lemma sameRule_nearby [TopologicalSpace α] [k.NeBot] (L : Layout f l n)
    (h : Nearby f l k) (hd : f.Decided k) : L.SameRule (h.layout L hd) :=
  ⟨rfl,rfl,rfl⟩
namespace SameRule
variable {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {i j : Fin (n+1)} {m : ℕ} {a : α} {b : Fin (n+1) → ℂ → ℂ}
  {A B C U p M ε : ℝ} {N : ℕ}
include h
lemma symm : G.SameRule L := ⟨h.scale.symm,h.child.symm,h.coeff.symm⟩
lemma dep : L.dep = G.dep := by unfold Layout.dep; rw [h.scale]
lemma map_chain (c : L.Chain i j m) : G.Chain i j m := by
  induction c with
  | free h' => exact .free (h.dep ▸ h')
  | step h' _ ih => exact .step (h.dep ▸ h') (h.child ▸ ih)
lemma chain : L.Chain = G.Chain := by
  funext i j m
  exact propext ⟨h.map_chain,h.symm.map_chain⟩
lemma root : L.root = G.root := by unfold Layout.root; simp only [h.chain]
lemma depth : L.depth = G.depth := by unfold Layout.depth; simp only [h.chain]
lemma caps : L.Caps = G.Caps := by unfold Caps; rw [h.dep,h.child]
lemma capped : L.capped = G.capped := by unfold Layout.capped; rw [h.caps]
lemma cap : L.cap = G.cap := by
  funext i
  by_cases hi : L.capped i
  · obtain ⟨j,hj⟩ := hi
    rw [L.cap_eq hj,G.cap_eq (h.caps ▸ hj),h.child]
  simp only [Layout.cap,← h.capped,hi,↓reduceDIte]
lemma tower : L.tower = G.tower := by unfold Layout.tower; rw [h.depth,h.scale,h.root]
lemma anchorLog : L.anchorLog = G.anchorLog := by unfold Layout.anchorLog; rw [h.scale]
lemma gap : L.gap = G.gap := by unfold Layout.gap; rw [h.anchorLog]
lemma eta : L.eta = G.eta := by unfold Layout.eta; rw [h.gap,h.scale,h.cap,h.anchorLog]
lemma anchorCap : L.anchorCap = G.anchorCap := by unfold Layout.anchorCap; rw [h.eta,h.scale,h.cap]
lemma slow : L.slow = G.slow := by
  unfold Layout.slow Layout.dep
  rw [h.anchorLog,h.scale,h.tower,h.capped,h.gap,h.anchorCap]
lemma rule : L.rule = G.rule := by
  unfold Layout.rule Layout.dep
  rw [h.slow,h.scale,h.coeff,h.depth,h.root,h.capped,h.eta,h.cap]
lemma path : L.path = G.path := by
  funext a b i s
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule,G.path_rule,h.rule]
    exact G.rule_congr (fun _ => rfl) (fun j hj _ => ih _ hj)
lemma realPath : L.realPath = G.realPath := by unfold Layout.realPath; rw [h.path]
lemma rate : L.rate = G.rate := by unfold Layout.rate; rw [h.realPath]
lemma sideFn : L.sideFn = G.sideFn := by unfold Layout.sideFn; rw [h.path]
lemma level : L.sideLevel = G.sideLevel := by unfold sideLevel sideRe; rw [h.sideFn]
lemma sector : L.FirstSector = G.FirstSector := by unfold FirstSector; rw [h.rate,h.path]
lemma angular : L.angularStrip = G.angularStrip := by unfold angularStrip; rw [h.rate]
lemma fixed (H : L.Fixed M) : G.Fixed M := by
  obtain ⟨ha,hb,hc,hd⟩ := H
  rw [h.dep,h.coeff,h.child] at hb hc hd
  exact ⟨ha,hb,hc,hd⟩
lemma geo (H : L.Geometry a b i B C A p ε) : G.Geometry a b i B C A p ε := by
  obtain ⟨ha,hb,hc⟩ := H
  unfold phase sideRe at ha
  rw [h.rate,h.path,h.sideFn] at ha
  rw [h.rate,h.path] at hb
  rw [h.rate,h.dep] at hc
  exact ⟨ha,hb,hc⟩
lemma slab {O ψ} (H : L.SlabData a b i O ψ B C) : G.SlabData a b i O ψ B C := by
  obtain ⟨ha,hb,hc⟩ := H
  rw [h.rate] at ha hb hc
  rw [h.path] at hb
  rw [h.realPath] at hc
  exact ⟨ha,hb,hc⟩
lemma strip {F D z side} (H : L.Strip M U ε N j C F D z side) :
    G.Strip M U ε N j C F D z side := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk⟩ := H
  rw [h.dep,h.child] at hj hk
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk⟩
lemma along {T : ℝ} (H : L.Along a b M A B C U ε N i T) :
    G.Along a b M A B C U ε N i T := by
  obtain ⟨ha,hb,hc,hd,he⟩ := H
  unfold gapAt at hc
  rw [h.realPath] at ha hb hc hd
  rw [h.dep,h.child] at hd
  rw [h.sector,h.realPath,h.rate,h.path,h.sideFn] at he
  exact ⟨ha,hb,hc,hd,fun j z hz => h.strip (he j z hz)⟩
public def test (D : L.TestPath a b A B U p) : G.TestPath a b A B U p where
  M := D.M
  N := D.N
  fixed := h.fixed D.fixed
  leading := D.leading
  exponent := D.exponent
  order := D.order
  rates := h.realPath ▸ D.rates
  gaps := h.realPath ▸ D.gaps
  along i hi := h.along (D.along i hi)
  ray := by rw [← h.path,← h.realPath]; exact D.ray
  band := D.band
  log := h.path ▸ D.log
  side := h.sideFn ▸ D.side
  outer := h.rate ▸ D.outer
  left := D.left
  level := h.level ▸ D.level
  strip := by
    rw [← h.sector,← h.realPath,← h.rate,← h.path,← h.sideFn]
    exact fun _ _ hz => h.strip (D.strip _ _ hz)
  status i := ⟨h.geo (D.geo i), D.inner i, D.zero i, h.path ▸ h.slab (D.slab i),
    by rw [← h.angular,← h.path,← h.rate]; exact D.deriv i⟩
public def moving {m : Filter β} (T : L.Moving m A B U p) : G.Moving m A B U p where
  a := T.a
  b := T.b
  D x := h.test (T.D x)
  M := T.M
  N := T.N
  common := T.common
  d := T.d
  start := T.start
  large := h.realPath ▸ T.large
  gaps := h.realPath ▸ T.gaps
end SameRule
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ChangeFilter
section -- module Hilbert16.Flags.NearTargets
noncomputable section
open Function Filter Asymptotics Set Topology
namespace Hilbert16.Elimination.Flagged
open Flags Layout
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
  {y : C.box.Y} {M A U p : ℝ}
public abbrev Site := ℕ × C.box.X × C.box.Y
public def around (y : C.box.Y) : Filter C.Site :=
  (C.sample y).bind fun x => map (fun v => (x.1,v)) (𝓝 (C.input x))
public def reset (x : C.Site) := C.back (x.2.1,C.box.y x.1)
public def ordinaryAt (x : C.Site) := (x.1,x.2.2)
lemma map_site (y : C.box.Y) : map Prod.snd (C.around y) = (C.box.free ×ˢ 𝓝 y).bind 𝓝 := by
  rw [C.input_filter]
  ext s
  change (∀ᶠ x in C.around y, x.2 ∈ s) ↔ ∀ᶠ x in (map C.input (C.sample y)).bind 𝓝, x ∈ s
  rw [around,eventually_bind,eventually_bind]
  rfl
lemma ordinaryAround (y : C.box.Y) : Tendsto C.ordinaryAt (C.around y) (C.sample y) := by
  have h₁ : Tendsto (fun x : C.Site => x.1) (C.around y) atTop := by
    intro s hs
    change ∀ᶠ x in C.around y, x.1 ∈ s
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_fst.eventually hs] with x hx
    change ∀ᶠ v in 𝓝 (C.input x), x.1 ∈ s
    exact Eventually.of_forall (fun _ => hx)
  have h₂ : Tendsto (fun x : C.Site => x.2.2) (C.around y) (𝓝 y) := by
    intro s hs
    change ∀ᶠ x in C.around y, x.2.2 ∈ s
    obtain ⟨V,hv,ho,hy⟩ := mem_nhds_iff.mp hs
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hy)] with x hx
    change ∀ᶠ v in 𝓝 (C.input x), v.2 ∈ s
    exact continuousAt_snd (mem_of_superset (ho.mem_nhds hx) hv)
  exact h₁.prodMk h₂
theorem reset_nearby {m : Filter C.Site} (hm : m ≤ C.around y) :
    Nearby C.frame (map (a ∘ C.σ) atTop) (map C.reset m) := by
  refine ⟨?_,fun _ hz => ?_⟩
  · intro s hs
    change ∀ᶠ x in m, C.reset x ∈ s
    refine hm (eventually_bind.mpr ?_)
    have he : ∀ᶠ i in atTop, s ∈ 𝓝 (a (C.σ i)) := eventually_bind.mp hs
    filter_upwards [tendsto_fst.eventually (C.domain.and he)] with x hx
    change ∀ᶠ v in 𝓝 (C.input x), C.back (v.1,C.box.y x.1) ∈ s
    have ht : ContinuousAt (fun v : C.box.X × C.box.Y => C.back (v.1,C.box.y x.1)) (C.input x) :=
      (C.analytic_back _).continuousAt.comp (continuousAt_fst.prodMk continuousAt_const)
    have he : C.back ((C.input x).1,C.box.y x.1) = a (C.σ x.1) := C.back_coords hx.1
    exact ht (show s ∈ 𝓝 (C.back ((C.input x).1,C.box.y x.1)) by rw [he]; exact hx.2)
  exact C.domain.mono fun _ hx => (C.reached.nodes_analytic C.initial hx _ hz).continuousAt
lemma bg_ordinaryAt (x : C.Site) {i : Fin (C.n+1)} (hi : C.layout.dep i) :
    C.bg i (C.ordinaryAt x) = C.layout.background i (C.back x.2) := by
  obtain ⟨A,b,h⟩ := C.affine (C.layout.eqn _ hi).affine
  unfold bg
  rw [Layout.background,dif_pos hi]
  exact (h _).trans (h x.2).symm
variable {m : Ultrafilter C.Site}
public def resetLayout (hm : (m : Filter C.Site) ≤ C.around y) :
    Layout C.frame (map C.reset m) C.n :=
  (C.reset_nearby hm).layout C.layout (C.frame.decided_ultra (m.map C.reset))
lemma reset_rule (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).SameRule C.layout :=
  ⟨rfl,rfl,rfl⟩
public def resetRay (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).Ray (m : Filter C.Site) :=
  (C.resetLayout hm).perturb tendsto_map (fun i => C.bg i ∘ C.ordinaryAt)
    (fun i hi => (C.bg_bounded y i hi).comp_tendsto ((C.ordinaryAround y).mono_left hm))
theorem reset_scales (hm : (m : Filter C.Site) ≤ C.around y) (j : Fin (C.n+1)) :
    (C.resetRay hm).Z j =ᶠ[(m : Filter C.Site)] C.scales j ∘ Prod.snd := by
  let G := C.resetLayout hm
  let R := C.resetRay hm
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : C.layout.dep j
    · have he : ∀ᶠ x in (m : Filter C.Site), ∀ k, k < j → R.Z k x = C.scales k x.2 := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with x hx
      have h := congrFun (R.eq_dep hj) x
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
      change R.F j x = (∑ k, C.layout.coeff j k * R.Z k x) + C.bg j (C.ordinaryAt x) at h
      change Real.exp (R.F j x) = C.scales j x.2
      rw [h,C.bg_ordinaryAt x hj,C.scales_dep hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : C.layout.coeff j k = 0
      · simp [hk]
      rw [hx k ((C.layout.coeff_le_child hk).trans_lt (C.layout.child_lt hj))]
    have he : R.Z j =ᶠ[(m : Filter C.Site)] G.scale j ∘ C.reset :=
      G.perturb_free tendsto_map (fun i => C.bg i ∘ C.ordinaryAt)
        (fun i hi => (C.bg_bounded y _ hi).comp_tendsto ((C.ordinaryAround y).mono_left hm)) hj
    filter_upwards [he] with x hx
    change R.Z j x = C.scales j (x.2.1,C.box.y x.1) at hx
    change R.Z j x = C.scales j x.2
    rw [hx,C.scales_free hj,C.scales_free hj]
theorem near_tests (hm : (m : Filter C.Site) ≤ C.around y) (H : C.layout.Fixed M) (hA : M ≤ A)
    (hp : p ∈ Icc 2 U) :
    ∃ T : C.layout.Moving (m : Filter C.Site) A 1 U p, (∀ x, T.stage 0 x ≤ 0) ∧
      (∀ᶠ x in (m : Filter C.Site), T.b x = (C.ray y).test (C.ordinaryAt x)) ∧
      ∀ᶠ x in (m : Filter C.Site), ∀ i, (T.D x).scale i 0 = C.weights.Z i.rev x.2 := by
  let h := C.reset_rule hm
  obtain ⟨Y,hY⟩ := C.ordinary_holo y 1
  have hh : ∀ᶠ x in (m : Filter C.Site), (C.resetLayout hm).Holo (1+1) Y ((C.resetRay hm).test x) := by
    filter_upwards [((C.ordinaryAround y).mono_left hm).eventually hY] with x hx
    exact ⟨hx.analytic,hx.symmetric,hx.bounded,hx.rate⟩
  obtain ⟨T,_,hd,hT⟩ := (h.symm.fixed H).moving hA hp (C.resetRay hm)
    (fun _ => show -(1:ℝ) < 0 by norm_num) tendsto_map hh
  refine ⟨h.moving T,?_,hT.mono (fun _ hx => hx.2),?_⟩
  · intro x
    change T.d x + 10*(0:ℕ) ≤ 0
    rw [hd]
    change (0:ℝ) + 10*(0:ℕ) ≤ 0
    norm_num
  filter_upwards [hT,eventually_all.mpr (C.reset_scales hm)] with x hx he i
  change Real.exp (C.layout.realPath (T.a x) (T.b x) i 0) = C.scales i.rev.rev x.2
  rw [← h.realPath,hx.1,hx.2,Fin.rev_rev]
  exact he i
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Flags.NearTargets
section -- module Hilbert16.Flags.RegularOrder
noncomputable section
open Function Set Filter Metric Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated
theorem Box.tendsto_nearby {B : Box} {Y : Type} [TopologicalSpace Y] {f : B.X × B.Y → Y} {y : Y}
    (h : Tendsto f B.ranges (𝓝 y)) (hc : ∀ᶠ q in B.ranges, ContinuousAt f q) :
    Tendsto f B.nearby (𝓝 y) := by
  refine tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hs),hc] with q hq ha
  exact ha.eventually hq
theorem Box.identical_of_nearby {B : Box} {f : B.Scalar} (hf : f =ᶠ[B.nearby] 0) : B.Identical f :=
  B.hits.eventually (eventually_bind.mp hf)
namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)
public def Analytic : Prop := ∀ᶠ q in B.ranges, ∀ i, AnalyticAt ℝ (D.Z i) q
theorem analytic_charge {q} (h : ∀ i, AnalyticAt ℝ (D.Z i) q) (a : Exponent n) :
    AnalyticAt ℝ (D.charge a) q :=
  Finset.analyticAt_sum _ fun i _ => (h i).const_smul
theorem analytic_monomial {q} (h : ∀ i, AnalyticAt ℝ (D.Z i) q) (a : Exponent n) :
    AnalyticAt ℝ (D.monomial a) q := (D.analytic_charge h a).neg.rexp
variable {P I : Type} [Fintype P] [Fintype I] {s : I → Exponent n}
theorem analytic_args {q} (h : ∀ i, AnalyticAt ℝ (D.Z i) q) :
    AnalyticAt ℝ (D.args s) q :=
  analyticAt_snd.prod (AnalyticAt.pi fun i => D.analytic_monomial h (s i))
theorem args_limit (hD : D.Analytic) (hs : ∀ i, 0 < s i) :
    Tendsto (D.args s) B.nearby (𝓝 (B.b,0)) :=
  Box.tendsto_nearby (tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr fun i => D.small (hs i) B.b))
    (hD.mono fun _ h => (D.analytic_args h).continuousAt)
variable (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}
omit [Fintype I] in
theorem generated_eq_sum : D.generated A F = ∑ p, D.monomial (A.shift p) * (F p ∘ D.args A.step) := by
  ext q
  rw [Finset.sum_apply]
  rfl
theorem generated_vanishes (hD : D.Analytic) (T : Flags.Generated.Expansion B.b F) (h : T.array A = 0) :
    D.generated A F =ᶠ[B.nearby] 0 := by
  have ht := D.args_limit hD A.pos
  filter_upwards [ht.fst_nhds.eventually (ball_mem_nhds B.b T.pos),
    (tendsto_zero_iff_norm_tendsto_zero.mp ht.snd_nhds).eventually (eventually_le_nhds T.pos)] with q hq hz
  exact T.vanishes A D.character h hq hz
variable {D} {f g : B.Scalar}
theorem Regular.analytic (hf : D.Regular f) (hD : D.Analytic) :
    ∀ᶠ q in B.nearby, AnalyticAt ℝ f q := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  have h := (D.args_limit hD A.pos).eventually (eventually_all.mpr fun p => (hF p).eventually_analyticAt)
  apply eventually_bind.mpr
  filter_upwards [hD,h.filter_mono B.ranges_le_nearby,eventually_bind.mp hf] with q ha hb he
  apply AnalyticAt.eventually_analyticAt
  apply AnalyticAt.congr _ he
  rw [generated_eq_sum]
  exact Finset.analyticAt_sum _ fun p _ =>
    (D.analytic_monomial ha _).mul ((hb p).comp (D.analytic_args ha))
public def First.congr (H : D.First f) (he : f =ᶠ[B.ranges] g) : D.First g where
  order := H.order
  coeff := H.coeff
  analytic := H.analytic
  nonzero := H.nonzero
  limit := by
    filter_upwards [H.limit, Box.ordinary_near he] with y hy he
    exact hy.congr' (he.mono fun q h => by simp only [normalize,Pi.div_apply,h])
theorem Regular.order (hf : D.Regular f) (hD : D.Analytic) :
    f =ᶠ[B.nearby] 0 ∨ Nonempty (D.First f) := by
  classical
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  obtain ⟨T⟩ := exists_expansion hF
  by_cases h : T.array A = 0
  · exact Or.inl (hf.symm.trans (D.generated_vanishes A hD T h))
  obtain ⟨H⟩ := D.generated_first A T h
  exact Or.inr ⟨H.congr (hf.filter_mono B.ranges_le_nearby)⟩
theorem Regular.asymptotic (hf : D.Regular f) (hD : D.Analytic) : D.Asymptotic f := by
  rcases hf.order hD with hh | hh
  · left
    filter_upwards [Box.ordinary_near (hh.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ h => h.symm)
  exact Or.inr hh
end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.RegularOrder
section -- module Hilbert16.Transfer.Tree.Lateral
noncomputable section
namespace Hilbert16.Flags.Layout.Moving
open Set Filter Topology Gluing
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ}
  {D : Tree n Y q} {t : ℝ}
variable {T} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
omit [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma terminal_sign (T : L.Moving m A B U p drift) (σ : Bool) (he : ε ∈ Ioc (0:ℝ) (1/2)) :
    ∀ᶠ x in T.half 0 (T.collar 0 ε) 0 (if σ then 1 else -1), Tree.sign (T.point ord x) = σ := by
  apply eventually_inf_principal.mpr
  filter_upwards [T.here _ _] with x hx hs
  have h₀ := ((T.D x.1).logRate 0).fast ((T.back _ _).le.trans hx.2)
  have ha : |T.angle 0 x| ≤ Real.pi/2 := hx.1.2.1
  have hn : T.angle 0 x ≠ 0 := by
    intro hv
    have h := hx.1.2.2.2
    change L.rate (T.a x.1) (T.b x.1) 0 x.2.re * Real.cos (T.angle 0 x) ≤ _ at h
    change 1 ≤ L.rate (T.a x.1) (T.b x.1) 0 x.2.re at h₀
    rw [hv,Real.cos_zero,mul_one] at h
    linarith [he.2]
  have hm : (T.Z 0 x).im = Real.exp (L.path (T.a x.1) (T.b x.1) 0 x.2).re * Real.sin (T.angle 0 x) :=
    Complex.exp_im _
  change 0 ≤ (if σ then 1 else -1) * T.angle 0 x at hs
  change decide (0 ≤ (T.Z 0 x).im) = σ
  rw [hm]
  cases σ
  · have ht : T.angle 0 x < 0 := lt_of_le_of_ne (by simpa using hs) hn
    have hp := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht) (by linarith [neg_le_abs (T.angle 0 x),Real.pi_pos])
    rw [Real.sin_neg] at hp
    simp only [decide_eq_false_iff_not,not_le]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_pos.mp hp)
  have ht : 0 < T.angle 0 x := lt_of_le_of_ne (by simpa using hs) (Ne.symm hn)
  exact decide_eq_true (mul_nonneg (Real.exp_pos _).le (Real.sin_pos_of_pos_of_lt_pi ht
    (by linarith [le_abs_self (T.angle 0 x),Real.pi_pos])).le)
omit [NormedSpace ℂ Y] in
lemma lateral_pair (T : L.Moving m A B U p drift) (σ : Bool) {g : Bool → Y → ℂ} {y : Y}
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ContinuousAt (g σ) y) :
    T.Lateral (T.eval ord (Tree.pair g).root) (if σ then 1 else -1) (g σ y) := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/2),tiny] with ε he hv
  refine ((hg.tendsto.comp ht).mono_left (inf_le_left.trans (T.collar_zone 0 0 hv))).congr' ?_
  exact (T.terminal_sign (ord := ord) σ he).mono fun x hx => congrArg (fun u => g u (ord x)) hx.symm
omit [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma lead_pair {D : Tree n Y 0} {v : Exponent 0} {g : Bool → Y → ℂ} {d : ℕ}
    (h : Tree.Lead J D v g d) : D = .pair g ∧ d = 0 := by cases h; exact ⟨rfl,rfl⟩
theorem Match.lateral_leaf {D : Tree n Y (q+1)} {v : Exponent (q+1)} {g : Bool → Y → ℂ} {d : ℕ}
    {μ : Fin (n+1) → ℝ} {y : Y}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y))
    (hg : ∀ σ,ContinuousAt (g σ) y) (hv : Tree.Lead J D v g d)
    (hμ : ∀ u, μ (down hq u) = ofLex v u) :
    T.Leaf R μ (g true y) (g false y) (top hq) w d := by
  induction q generalizing w d with
  | zero =>
    cases hv with
    | @step q V H S s v F e hz hv =>
      obtain ⟨he,rfl⟩ := lead_pair hv
      have hs : μ 0 = s := hμ 0
      have hb := hm.budget hl hf hk ho hz
      have hu (σ : Bool) : T.Lateral (Moving.child R w s) (if σ then 1 else -1) (g σ y) := by
        rw [hm.child,he]
        exact T.lateral_pair σ ht (hg σ)
      subst s
      exact .terminal _ _ hb (hu true) (hu false)
  | succ q ih =>
    cases hv with
    | @step j V H S s v F e hz hv =>
      have hi : top hq ≠ 0 := by intro h; have h := congrArg Fin.val h; change q+1=0 at h; omega
      have hs : μ (top hq) = s := by simpa [down_zero,Exponent.cons] using hμ 0
      have hu : ∀ u : Fin (q+1), μ (down ((Nat.le_succ _).trans hq) u) = ofLex v u := by
        intro u
        simpa [down_succ,Exponent.cons] using hμ u.succ
      have ha := ih (hm.next s) (hl.2 s) (hf.2.1 s) hv hu
      have hb := hm.budget hl hf hk ho hz
      subst s
      exact .step _ _ _ hi hb _ ha
theorem Fits.lateral_leaf {D : Tree n Y (n+1)} {v : Exponent (n+1)} {g : Bool → Y → ℂ} {d : ℕ} {y : Y}
    (hf : T.Fits ord D le_rfl) (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (ht : Tendsto ord (T.points 0 (T.zone 0)) (𝓝 y)) (hg : ∀ σ,ContinuousAt (g σ) y)
    (hv : Tree.Lead J D v g d) :
    T.Leaf (T.bands ord J D) (coefficients v) (g true y) (g false y) (Fin.last n) [] d := by
  refine (T.match_bands D J ord).lateral_leaf hl hf hk ho ht hg hv ?_
  intro u
  change ofLex v (u.rev.rev) = _
  rw [Fin.rev_rev]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Transfer.Tree.Lateral
section -- module Hilbert16.Transfer.Tree.Probe
noncomputable section
namespace Hilbert16.Elimination.Flagged
open Set Filter Topology Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {A : ℝ} {y : C.box.Y}
public def coordsAt (ξ : C.box.Y → Y) (w : (ℕ × C.box.Y) × ℂ) := ξ w.1.2
public def pointAt (ξ : C.box.Y → Y) (w : C.box.X × C.box.Y) : Point C.n Y :=
  (fun i => (C.weights.Z i.rev w:ℂ),ξ w.2)
public structure Reading (ξ : C.box.Y → Y) (bg : Fin (C.n+1) → Y → ℂ) (J : Set C.box.Y)
    (D : Tree C.n Y (C.n+1)) (g : C.box.Scalar) : Prop where
  isOpen : IsOpen J
  conn : IsPreconnected J
  mem : C.box.b ∈ J
  analytic : AnalyticOnNhd ℝ ξ J
  background : ∀ w : ℕ × C.box.Y, w.2 ∈ J → ∀ i, C.layout.dep i → bg i (ξ w.2) = C.bg i w
  value : ∀ y ∈ J, ∀ᶠ w in C.sample y, D.root (C.pointAt ξ (C.input w)) = g (C.input w)
  tree : C.layout.Certified bg (ξ '' J) D le_rfl
  holo : ∀ᶠ A in atTop, C.layout.HoloAll A bg (ξ '' J) D.root
variable {C}
omit [IsScalarTower ℝ ℂ Y] in
lemma Reading.probe (h : C.Reading ξ bg J D g) (hy : y ∈ J) (d : ℕ) :
    ∃ (A B : ℝ) (T : C.layout.Moving (C.sample y) A B 2 2) (K : Set Y),
      C.layout.FitsAll A bg (ξ '' J) D le_rfl ∧ C.layout.HoloAll A bg (ξ '' J) D.root ∧
      T.Inputs bg (ξ '' J) K (C.coordsAt ξ) ∧ Tendsto (C.coordsAt ξ) (T.points 0 (T.zone 0)) (𝓝 (ξ y)) ∧
      (∀ᶠ w in C.sample y, T.eval (C.coordsAt ξ) D.root (w,0) = g (C.input w)) ∧
      (∀ᶠ w in C.sample y, T.stage d w ≤ 0) ∧
      ∀ᶠ w in C.sample y, ∀ i, (T.D w).scale i 0 = C.weights.Z i.rev (C.input w) := by
  obtain ⟨M,hM⟩ := C.layout.exists_fixed
  obtain ⟨A,hA,hf,hh⟩ := ((eventually_ge_atTop M).and (h.tree.fits.and h.holo)).exists
  let B := 10*(d:ℝ)+1
  obtain ⟨T,_,hs,he,hc⟩ := C.ordinary_tests (B := B) hM hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ y d le_rfl
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset h.isOpen hy
  obtain ⟨P,hP⟩ := C.ordinary_holo y B
  let K := ξ '' W
  have ht : Tendsto (fun w : (ℕ × C.box.Y) × ℂ => w.1.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    tendsto_snd.comp (T.anchor _ _)
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  refine ⟨A,B,T,K,hf,hh,?_,(h.analytic _ hy).continuousAt.tendsto.comp ht,?_,Eventually.of_forall hs,hc⟩
  · refine ⟨image_mono hj,⟨hW.image_of_continuousOn (h.analytic.continuousOn.mono hj),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w => (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he.2]
      exact h.background _ (hj hw) _ hi
    filter_upwards [he,hP] with w he hP
    rw [he.2]
    exact hP.on_smaller (by linarith)
  filter_upwards [hc,h.value y hy] with w hc hv
  unfold Moving.eval
  rw [← hv]
  congr 1
  refine Prod.ext (funext fun i => ?_) rfl
  exact ((T.D w).scale_ray _ ((T.back d w).le.trans (hs w))).trans (congrArg Complex.ofReal (hc i))
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Transfer.Tree.Probe
section -- module Hilbert16.Transfer.Tree.Resolved
noncomputable section
namespace Hilbert16.Elimination.Flagged
open Set Filter Topology Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {A : ℝ} {y : C.box.Y}
variable {C} (h : C.Reading ξ bg J D g)
include h
omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.identical (hn : D.Null (ξ '' J)) (hy : y ∈ J) :
    g =ᶠ[C.box.free ×ˢ 𝓝 y] 0 := by
  obtain ⟨A,B,T,K,hf,hh,hi,_,hv,hs,_⟩ := h.probe hy 0
  have ht := hf.zero_roots h.tree.legal hi hh hn _ hv hs
  rw [C.input_filter]
  change ∀ᶠ w in C.sample y, g (C.input w) = 0
  exact ht.mono fun _ h => h.value
omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.normalized {v : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D v f d) (hy : y ∈ J) (ha : ContinuousAt f (ξ y)) :
    (f (ξ y)).im = 0 ∧ Tendsto (C.weights.normalize v g) (C.box.free ×ˢ 𝓝 y) (𝓝 (f (ξ y)).re) := by
  obtain ⟨A,B,T,K,hf',_,hi,ht,hv,hs,hc⟩ := h.probe hy d
  let R := T.bands (C.coordsAt ξ) (ξ '' J) D
  have hm := (T.match_bands D (ξ '' J) (C.coordsAt ξ)).root
  have hl := (hf' T hi).leaf h.tree.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hm] at hr hv
  obtain ⟨_,hu⟩ := hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) hs
  have hv' : Tendsto (fun w => (C.weights.normalize v g (C.input w):ℂ)) (C.sample y) (𝓝 (f (ξ y))) := by
    refine hu.congr' ?_
    filter_upwards [hv,hs,hc] with w hv hs hc
    change (R w).band [] 0 = _ at hv
    change T.factors (Moving.coefficients v) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
    rw [T.factors_match _ _ ((T.back _ _).le.trans hs) hc,Complex.ofReal_zero,hv]
    simp [Scales.normalize,div_eq_mul_inv,mul_comm]
  have ha := Complex.continuous_im.continuousAt.tendsto.comp hv'
  have hb := Complex.continuous_re.continuousAt.tendsto.comp hv'
  refine ⟨tendsto_nhds_unique ha tendsto_const_nhds,?_⟩
  rw [C.input_filter,tendsto_map'_iff]
  exact hb
omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.diagonal (v : Exponent (C.n+1)) (f : Bool → Y → ℂ) (d : ℕ)
    (hf : Tree.Lead (ξ '' J) D v f d) (ha : ∀ σ,AnalyticOnNhd ℂ (f σ) (ξ '' J)) :
    EqOn (f false) (f true) (ξ '' J) := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨A,B,T,K,hf',_,hi,ht,_,hs,_⟩ := h.probe hy d
  have hl := (hf' T hi).lateral_leaf h.tree.legal hi.subset hi.band ht
    (fun σ => (ha σ _ (mem_image_of_mem _ hy)).continuousAt) hf
  have hr := (hf' T hi).regular
  rw [← (T.match_bands D (ξ '' J) (C.coordsAt ξ)).root] at hr
  exact (hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) hs).1.symm
theorem Reading.resolved : C.box.Resolved g := by
  by_cases hn : D.Null (ξ '' J)
  · left
    filter_upwards [h.isOpen.mem_nhds h.mem] with y hy
    exact tendsto_const_nhds.congr' (h.identical hn hy).symm
  obtain ⟨v,f,d,hf,ha,_,⟨y,hy,rfl⟩,hne⟩ := h.tree.legal.first hn h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ a J := fun y hy =>
    (Complex.reCLM.analyticAt _).comp (((ha _ (mem_image_of_mem _ hy)).restrictScalars (𝕜 := ℝ)).comp (h.analytic _ hy))
  have ht y (hy : y ∈ J) := h.normalized hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem hz hy
    exact hne (Complex.ext he (ht _ hy).1)
  right
  refine ⟨C.weights.leading v g a (hh _ h.mem) hb ?_⟩
  filter_upwards [h.isOpen.mem_nhds h.mem] with y hy
  exact (ht _ hy).2
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Transfer.Tree.Resolved
section -- module Hilbert16.Flags.NearIdentity
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Gluing
variable {α : Type} {β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {ord : β × ℂ → Y}
theorem FitsAll.null_origin (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (hh : L.HoloAll A bg J D.root) (hn : D.Null J)
    (hs : ∀ᶠ x in m, T.stage 0 x ≤ 0) :
    ∀ᶠ x in m, T.eval ord D.root (x,0) = 0 := by
  let R := T.bands ord J D
  have he := (T.match_bands D J ord).root
  have hr := (hf T hi).regular
  have ha := hh T hi
  rw [← he] at hr ha ⊢
  filter_upwards [hf.expands hl hi,hr.fixed,T.fixed ha,T.every.mp ha,hs] with x he hr ha ha' hs
  have hz : AnalyticOnNhd ℝ (fun t : ℝ => (R x).band [] t) (Ici 0) := by
    intro u hu
    have ht := hs.trans hu
    have h := ha' (u:ℂ) ((T.D x).ray_zone _ ((T.back 0 _).le.trans ht)) ht
    exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt u)
  let P := T.D x
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := P.root_setting ha hr.growth
  let H := P.root (R x) trivial (TestPath.Regular.of_hol ha hr.growth)
  have h₀ : (P.chart (R x)).ZeroAt H := Tree.null_bands hn (fun z => T.point ord (x,z))
  have h₁ := (P.chart (R x)).root_zero he.allOrders h₀ S hhol hq hp
    (hu.mono fun _ hu => ⟨congrFun hS _,hu.2.trans (le_add_of_nonneg_right zero_le_one)⟩) hX hfront hin
  have h₂ : ∀ᶠ u : ℝ in atTop, (R x).band [] u = 0 :=
    hu.mono fun _ hu => (congrFun hS _).symm.trans (h₁ hu.1)
  exact Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hz h₂ (mem_Ici.mpr le_rfl)
end Hilbert16.Flags.Layout
namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {y : C.box.Y}
  (h : C.Reading ξ bg J D g)
include h
omit [IsScalarTower ℝ ℂ Y] in
lemma Reading.null_site (hn : D.Null (ξ '' J)) (hy : y ∈ J)
    (m : Ultrafilter C.Site) (hm : (m : Filter C.Site) ≤ C.around y) :
    ∀ᶠ w in (m : Filter C.Site), D.root (C.pointAt ξ w.2) = 0 := by
  obtain ⟨M,hM⟩ := C.layout.exists_fixed
  obtain ⟨A,hA,hf,hh⟩ := ((eventually_ge_atTop M).and (h.tree.fits.and h.holo)).exists
  obtain ⟨T,hs,he,hc⟩ := C.near_tests hm hM hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset h.isOpen hy
  obtain ⟨P,hP⟩ := C.ordinary_holo y 1
  let ord := fun w : C.Site × ℂ => ξ w.1.2.2
  have ho := (C.ordinaryAround y).mono_left hm
  have ht : Tendsto (fun w : C.Site × ℂ => w.1.2.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    (tendsto_snd.comp ho).comp (T.anchor _ _)
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  have hi : T.Inputs bg (ξ '' J) (ξ '' W) ord := by
    refine ⟨image_mono hj,⟨hW.image_of_continuousOn (h.analytic.continuousOn.mono hj),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w =>
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he]
      exact h.background (C.ordinaryAt w.1) (hj hw) _ hi
    filter_upwards [he,ho.eventually hP] with w he hP
    rw [he]
    exact hP.on_smaller (by norm_num)
  filter_upwards [hc,hf.null_origin h.tree.legal hi hh hn (Eventually.of_forall hs)] with w hc hv
  have he : T.point ord (w,0) = C.pointAt ξ w.2 := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact ((T.D w).scale_ray _ ((T.back 0 w).le.trans (hs w))).trans (congrArg Complex.ofReal (hc i))
  change D.root (C.pointAt ξ w.2) = 0
  rw [← he]
  exact hv
omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.null_near (hn : D.Null (ξ '' J)) (hy : y ∈ J) :
    ∀ᶠ w in (C.box.free ×ˢ 𝓝 y).bind 𝓝, D.root (C.pointAt ξ w) = 0 := by
  have he : {w : C.Site | D.root (C.pointAt ξ w.2) = 0} ∈ C.around y := by
    rw [← le_principal_iff,le_iff_ultrafilter]
    exact fun m hm => le_principal_iff.mpr (h.null_site hn hy m hm)
  rw [← C.map_site y,eventually_map]
  exact he
omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.null_identical (hn : D.Null (ξ '' J))
    (hv : ∀ᶠ i in atTop, ∀ᶠ w in 𝓝 (C.box.atHit i), D.root (C.pointAt ξ w) = g w) :
    C.box.Identical g := by
  filter_upwards [C.box.hits.eventually (eventually_bind.mp (h.null_near hn h.mem)),hv] with i hi hv
  filter_upwards [hi,hv] with w hw he
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)
theorem Reading.first_of_nonnull (hn : ¬ D.Null (ξ '' J)) : Nonempty (C.weights.First g) := by
  obtain ⟨v,f,d,hf,ha,_,⟨y,hy,rfl⟩,hne⟩ := h.tree.legal.first hn h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ a J := fun y hy =>
    (Complex.reCLM.analyticAt _).comp (((ha _ (mem_image_of_mem _ hy)).restrictScalars (𝕜 := ℝ)).comp (h.analytic _ hy))
  have ht y (hy : y ∈ J) := h.normalized hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem hz hy
    exact hne (Complex.ext he (ht _ hy).1)
  refine ⟨⟨v,a,hh _ h.mem,hb,?_⟩⟩
  filter_upwards [h.isOpen.mem_nhds h.mem] with y hy
  exact (ht _ hy).2
theorem Reading.identity_or_first
    (hv : ∀ᶠ i in atTop, ∀ᶠ w in 𝓝 (C.box.atHit i), D.root (C.pointAt ξ w) = g w) :
    C.box.Identical g ∨ Nonempty (C.weights.First g) := by
  by_cases hn : D.Null (ξ '' J)
  · exact Or.inl (h.null_identical hn hv)
  exact Or.inr (h.first_of_nonnull hn)
theorem Reading.nearby_or_first (hv : ∀ᶠ w in C.box.nearby, D.root (C.pointAt ξ w) = g w) :
    g =ᶠ[C.box.nearby] 0 ∨ Nonempty (C.weights.First g) := by
  by_cases hn : D.Null (ξ '' J)
  · left
    filter_upwards [h.null_near hn h.mem,hv] with w hw he
    exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)
  exact Or.inr (h.first_of_nonnull hn)
end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Flags.NearIdentity
end
namespace H16_SM
open scoped Classical Topology
public def m6 : Prop := type_of% @Hilbert16.Elimination.Flagged.Reading.nearby_or_first
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m6
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 => h2 hc a1 a2 a5 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1
