import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[16] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Elimination
private theorem axial_analytic : ∀ {E : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace Real E] {f : E → Real} {b : E},AnalyticAt Real f b → ∀ (k : Nat) (v : E),AnalyticAt Real (axial f k v) b := @H16CutA.t139 _ca
@[simp] private theorem axial_zero : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : Module Real E] (f : E → Real) (v b : E),Eq (axial f (0 : Nat) v b) (f b) := @H16CutA.t141 _ca
private theorem contact : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {l : Filter P} {f : Prod P Real → Real} {t : Real} {m : Nat},LT.lt (0 : Nat) m → ∀ {c : Real},Ne c (0 : Real) → Filter.Eventually (fun (q : Prod P Real) => AnalyticAt Real f q) (SProd.sprod l (nhds t)) → Filter.Tendsto (vertical f m) (SProd.sprod l (nhds t)) (nhds c) → Filter.Tendsto (vertical f (HSub.hSub m (1 : Nat))) (SProd.sprod l (nhds t)) (nhds (0 : Real)) → Nonempty (Coordinate l (vertical f (HSub.hSub m (1 : Nat))) t) := @H16CutA.t143 _ca
private theorem vertical_succ : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {m : Nat} {q : Prod P Real},DifferentiableAt Real (vertical f m) q → Eq (vertical f (HAdd.hAdd m (1 : Nat)) q) (DFunLike.coe (fderiv Real (vertical f m) q) (Prod.mk ((0 : P)) ((1 : Real)))) := @H16CutA.t149 _ca
@[simp] private theorem vertical_zero : ∀ {P : Type} (f : Prod P Real → Real),Eq (vertical f (0 : Nat)) f := @H16CutA.t150 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box
private theorem ordinary_near : ∀ {B : Elimination.Box} {p : Prod (X B) (Y B) → Prop},Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (ranges B) → Filter.Eventually (fun (y : Y B) => Filter.Eventually (fun (q : Prod (X B) (Y B)) => p q) (SProd.sprod (free B) (nhds y))) (nhds (b B)) := @H16CutA.t49 _ca
private theorem ranges_le_nearby : ∀ (B : Elimination.Box),LE.le (ranges B) (nearby B) := @H16CutA.t50 _ca
private theorem stable_of_limit : ∀ {B : Elimination.Box} {F : Scalar B} {c : Real},Filter.Tendsto F (ranges B) (nhds c) → Ne c (0 : Real) → Stable B F := @H16CutA.t53 _ca
end Hilbert16.Elimination.Box
namespace Hilbert16.Elimination.Box.Axis
private theorem axial_vertical : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B) (f : Elimination.Box.Y B → Real) (p : E A) (t : Real) (k : Nat),Eq (Elimination.axial f k (DFunLike.coe (e A) (Prod.mk ((0 : E A)) ((1 : Real)))) (read A (Prod.mk (p) (t)))) (Elimination.jet (fun (z : Real) => f (read A (Prod.mk (p) (z)))) t k) := @H16CutA.t31 _ca
private theorem put_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Filter.Tendsto (put A) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (Elimination.Box.ranges B) := @H16CutA.t33 _ca
end Hilbert16.Elimination.Box.Axis
namespace Hilbert16.Elimination.Box.Axis.Order
private theorem data : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real} {A : Elimination.Box.Axis B} {m : Nat},Elimination.Box.Axis.Order A g m → Elimination.Box.Limits B F g → And (Ne (Elimination.jet (Elimination.Box.Axis.profile A g) (Elimination.Box.Axis.t A) m) (0 : Real)) (∀ (k : Nat),LT.lt k m → Filter.Tendsto (Elimination.vertical (Elimination.Box.Axis.field A F) k) (SProd.sprod (Elimination.Box.ranges (Elimination.Box.Axis.rest A)) (nhds (Elimination.Box.Axis.t A))) (nhds (0 : Real))) := @H16CutA.t25 _ca
end Hilbert16.Elimination.Box.Axis.Order
namespace Hilbert16.Elimination.Box.Limits
private theorem direction_of_zero : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → Not (Filter.EventuallyEq (nhds (Elimination.Box.b B)) g (0 : Elimination.Box.Y B → Real)) → Eq (g (Elimination.Box.b B)) (0 : Real) → Exists fun (A : Elimination.Box.Axis B) => Exists fun (m : Nat) => Elimination.Box.Axis.Order A g m := @H16CutA.t44 _ca
private theorem values : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B} {g : Elimination.Box.Y B → Real},Elimination.Box.Limits B F g → Filter.Tendsto F (Elimination.Box.ranges B) (nhds (g (Elimination.Box.b B))) := @H16CutA.t47 _ca
end Hilbert16.Elimination.Box.Limits
namespace Hilbert16.Elimination.Box.Stable
private theorem visible : ∀ {B : Elimination.Box} {F : Elimination.Box.Scalar B},Elimination.Box.Stable B F → ∀ (L : Elimination.Floor Filter.atTop),Elimination.Floor.Visible L (comp F (Elimination.Box.atHit B)) := @H16CutA.t48 _ca
end Hilbert16.Elimination.Box.Stable
namespace Hilbert16.Elimination.Chart
private theorem monomial_of_stable : ∀ {B : Elimination.Chart} {F : Scalar B},Elimination.Box.Stable (box B) F → Monomial B F := @H16CutA.t70 _ca
end Hilbert16.Elimination.Chart
namespace Hilbert16.Elimination.Chart.Unit
private theorem first : ∀ {B : Elimination.Chart} {F : Elimination.Chart.Scalar B} {a : Flags.Exponent (Elimination.Chart.n B)},Elimination.Chart.Unit B F a → Elimination.Scales.Asymptotic (Elimination.Chart.W B) (Elimination.Scales.normalize (Elimination.Chart.W B) a F) → Exists fun (H : Elimination.Scales.First (Elimination.Chart.W B) F) => And (Eq (Elimination.Scales.First.order H) a) (Ne (Elimination.Scales.First.coeff H (Elimination.Box.b (Elimination.Chart.box B))) (0 : Real)) := @H16CutA.t66 _ca
end Hilbert16.Elimination.Chart.Unit
namespace Hilbert16.Elimination.Floor
private theorem moderate_const : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E),Moderate D fun (x : ι) => c := @H16CutA.t103 _ca
private theorem moderate_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Moderate D f := @H16CutA.t105 _ca
private theorem visible_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Ne v (0 : E) → Visible D f := @H16CutA.t108 _ca
end Hilbert16.Elimination.Floor
namespace Hilbert16.Elimination.Floor.Moderate
private theorem transfer : ∀ {ι : Type} {l : Filter ι} {D L : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Moderate L f → Elimination.Floor.Visible D (Elimination.Floor.r L) → Elimination.Floor.Moderate D f := @H16CutA.t83 _ca
end Hilbert16.Elimination.Floor.Moderate
namespace Hilbert16.Elimination.Floor.Negligible
private theorem div : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f g : ι → Real},Elimination.Floor.Negligible D f → Elimination.Floor.Visible D g → Elimination.Floor.Negligible D fun (i : ι) => HDiv.hDiv (f i) (g i) := @H16CutA.t85 _ca
end Hilbert16.Elimination.Floor.Negligible
namespace Hilbert16.Elimination.Floor.Visible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.EventuallyEq l f g → Elimination.Floor.Visible D g := @H16CutA.t91 _ca
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Moderate D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Visible D w := @H16CutA.t92 _ca
private theorem inverse : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → Elimination.Floor.Moderate D fun (i : ι) => Inv.inv (f i) := @H16CutA.t93 _ca
private theorem mul : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Visible D v → Elimination.Floor.Visible D fun (i : ι) => HMul.hMul (u i) (v i) := @H16CutA.t94 _ca
private theorem nonzero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => Ne (f i) (0 : E)) l := @H16CutA.t95 _ca
private theorem of_le : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) (Norm.norm (g i))) l → Elimination.Floor.Visible D g := @H16CutA.t97 _ca
private theorem pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → ∀ (k : Nat),Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (f i) k := @H16CutA.t100 _ca
end Hilbert16.Elimination.Floor.Visible
namespace Hilbert16.Elimination.RootBox
private theorem sheet : ∀ {P E : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] [FiniteDimensional Real P] [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace Real E] [inst_5 : FiniteDimensional Real E] {F : Prod P E → E} {U : Set P} {A : ContinuousLinearMap (RingHom.id Real) E E} {x : E} {r : Real} (B : Elimination.RootBox U F A x r),Sheet U (SProd.sprod U (Metric.closedBall x r)) F (root B) := @H16CutA.t111 _ca
end Hilbert16.Elimination.RootBox
namespace Hilbert16.Elimination.Scales
private theorem regular_monomial : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) (d : Flags.Exponent n),Regular D (monomial D d) := @H16CutA.t134 _ca
private theorem regular_ordinary : ∀ {B : Elimination.Box} {n : Nat} (D : Elimination.Scales B n) {f : Elimination.Box.Y B → Real},AnalyticAt Real f (Elimination.Box.b B) → Regular D fun (q : Prod (Elimination.Box.X B) (Elimination.Box.Y B)) => f (Prod.snd q) := @H16CutA.t135 _ca
end Hilbert16.Elimination.Scales
namespace Hilbert16.Elimination.Scales.Asymptotic
private theorem bounded : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Asymptotic D F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (AnalyticAt Real g (Elimination.Box.b B)) (Elimination.Box.Converges B F g) := @H16CutA.t112 _ca
end Hilbert16.Elimination.Scales.Asymptotic
namespace Hilbert16.Elimination.Scales.Differentiated
private theorem asymptotic : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → Elimination.Scales.Asymptotic W F := @H16CutA.t114 _ca
private theorem bounded : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (Elimination.Box.Converges B F g) (Elimination.Box.Limits B F g) := @H16CutA.t115 _ca
private theorem limits : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → ∀ {g : Elimination.Box.Y B → Real},AnalyticAt Real g (Elimination.Box.b B) → Elimination.Box.Converges B F g → Elimination.Box.Limits B F g := @H16CutA.t116 _ca
end Hilbert16.Elimination.Scales.Differentiated
namespace Hilbert16.Elimination.Scales.First
private theorem small : ∀ {B : Elimination.Box} {n : Nat} {D : Elimination.Scales B n} {F : Elimination.Box.Scalar B} (H : Elimination.Scales.First D F),LT.lt (0 : Flags.Exponent n) (order H) → Elimination.Box.Small B F := @H16CutA.t118 _ca
end Hilbert16.Elimination.Scales.First
namespace Hilbert16.Expansion.Decays
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags.Generated.Generators
private theorem inputs_small : ∀ {K : Type} {P : Type} {I : Type} {α : Type} [inst : RCLike K] {n : Nat} (A : Flags.Generated.Generators n P I) (χ : MonoidHom (Multiplicative (Flags.Exponent n)) (α → K)) {l : Filter α},(∀ (a : Flags.Exponent n),LT.lt (0 : Flags.Exponent n) a → Filter.Tendsto (DFunLike.coe χ (DFunLike.coe Multiplicative.ofAdd a)) l (nhds (0 : K))) → Filter.Tendsto (inputs A χ) l (nhds (0 : I → K)) := @H16CutA.t182 _ca
end Hilbert16.Flags.Generated.Generators
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Transfer.Clusters.Transport
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
public structure Mode (L : Letters I) where
  g : I → ℂ
  c : ℂ
  z : ℂ
namespace Mode
variable {L : Letters I} (S : Mode L)
public def letter (i : I) (t : ℂ) :=
  S.g i * Complex.exp (-value (L.left i) S.c*t) * Complex.exp (-value (L.right i) S.c*(S.z-t))
public def factor (w : List I) (t : ℂ) := L.coeff S.g w * Complex.exp (-value (L.charge w) S.c*t)
public def gain (w : List I) (t : ℂ) := S.factor w t * kernel (L.costs w) (S.c,S.z-t)
public def debit (w : List I) (t : ℂ) := S.factor w t * kernel (L.rest w) (S.c,S.z-t)
public def read (w : List I) (t u : ℂ) := S.gain w t * u^L.order w
public def loss (w : List I) (t u : ℂ) := S.debit w t * u^L.order w
public def deriv (w : List I) (t u : ℂ) := S.gain w t * (L.order w:ℂ) * u^(L.order w-1)
public def endpt (u : ℂ) := ∑' w, S.read w 0 u
@[simp] lemma loss_nil (t u) : S.loss [] t u = 0 := by simp [loss,debit,Letters.rest,kernel]
lemma terminal (w : List I) (u : ℂ) : S.read w S.z u = if w=[] then u else 0 := by
  cases w with
  | nil => simp [read,gain,factor,Letters.order,Letters.charge,Letters.costs,Letters.rest,Letters.coeff]
  | cons i w => simp [read,gain,Letters.costs,Letters.rest]
lemma initial (w : List I) (u : ℂ) :
    S.read w 0 u = L.coeff S.g w * kernel (L.costs w) (S.c,S.z) * u^L.order w := by
  simp [read,gain,factor]
theorem cancellation (i : I) (w : List I) (t u : ℂ) :
    S.loss (i::w) t u = S.deriv w t u * (S.letter i t * u^L.degree i) := by
  simp only [loss,debit,deriv,gain,letter,factor,Letters.rest,Letters.charge_cons,Letters.coeff,
    Letters.order,value_add,neg_add_rev,add_mul,Complex.exp_add,pow_add,shift,Letters.costs]
  ring
lemma gain_deriv (w : List I) (t : ℂ) : HasDerivAt (S.gain w)
    ((L.order w:ℂ)*value L.damp S.c*S.gain w t-S.debit w t) t := by
  have he := (differential (L.lead w) (L.rest w) S.c (S.z-t)).comp_of_eq t ((hasDerivAt_id' t).const_sub S.z) rfl
  have hf := (((hasDerivAt_id' t).const_mul (-value (L.charge w) S.c)).cexp).const_mul (L.coeff S.g w)
  have hh : value (L.lead w) S.c = (L.order w:ℂ)*value L.damp S.c + value (L.charge w) S.c := by
    change linear S.c (L.order w • L.damp + L.charge w) = _
    rw [map_add,map_nsmul,nsmul_eq_mul]
    rfl
  refine (hf.mul he).congr_deriv ?_
  simp only [Function.comp_apply,hh,gain,debit,factor,Letters.costs]
  ring
lemma read_deriv {f : ℝ → ℂ} {t : ℝ} {v : ℂ} (hd : HasDerivAt f (v-value L.damp S.c*f t) t) (w : List I) :
    HasDerivAt (fun t : ℝ => S.read w t (f t)) (S.deriv w t (f t)*v - S.loss w t (f t)) t := by
  have he := (S.gain_deriv w t).comp_of_eq t (ofReal_deriv t) rfl
  refine (he.mul (hd.pow (L.order w))).congr_deriv ?_
  simp only [Function.comp_apply,Pi.pow_apply,loss,deriv]
  cases L.order w with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,pow_succ]; ring
end Mode
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Transport
section -- module Hilbert16.Transfer.Clusters.Site
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Mode
variable {L : Letters I} (S : Mode L)
variable {A M : ℝ} {t u : ℂ}
public structure Site (A : ℝ) (t u : ℂ) : Prop where
  unit : ‖u‖ ≤ 1
  axis : ∃ T, L.Axis S.c (S.z-t) A T
  early : L.Generators (sector S.c t 0 le_rfl)
public def field (t u : ℂ) := ∑' i, S.letter i t * u^L.degree i
namespace Site
variable {S} (h : S.Site A t u) {B : L.Budget A M} (hg : B.Fits S.g)
lemma initial {T} (hv : L.Axis S.c S.z A T) (hu : ‖u‖ ≤ 1) : S.Site A 0 u := by
  have he (a : Charge) : a ∈ sector S.c 0 0 le_rfl := by simp [sector,total]
  exact ⟨hu,⟨T,by simpa using hv⟩,⟨he _,fun _ => he _,fun _ => he _⟩⟩
lemma real {c z t : ℝ} (hc : S.c = c) (hz : S.z = z) (hA : 0 < A)
    (hp : L.Positive (height c) A) (ht : t ∈ Icc 0 z) (hu : ‖u‖ ≤ 1) : S.Site A t u := by
  have he (a : Charge) (h : 0 ≤ height c a) : a ∈ sector S.c t 0 le_rfl := by
    change 0*‖value a S.c‖ ≤ total a S.c t
    rw [hc,zero_mul]
    exact (mul_nonneg ht.1 (norm_nonneg _)).trans (real_sector _ _ ht.1 h)
  refine ⟨hu,⟨z-t,?_⟩,⟨he _ hp.damp,fun i => he _ (hp.left i),fun i => he _ (hp.right i)⟩⟩
  rw [hc,hz,← Complex.ofReal_sub]; exact hp.real hA (sub_nonneg.mpr ht.2)
include h
lemma power (j : ℕ) : ‖u^j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.unit
omit h in
lemma left_exp {a} (ha : a ∈ sector S.c t 0 le_rfl) : ‖Complex.exp (-value a S.c*t)‖ ≤ 1 := by
  rw [exp_total,Real.exp_le_one_iff,neg_nonpos]
  exact (le_of_eq (zero_mul _).symm).trans ha
lemma right_exp (i : I) : ‖Complex.exp (-value (L.right i) S.c*(S.z-t))‖ ≤ 1 := by
  obtain ⟨_,ha⟩ := h.axis
  rw [exp_total,Real.exp_le_one_iff,neg_nonpos]
  exact (mul_nonneg ha.axis (norm_nonneg _)).trans (ha.angle.right i)
include hg
lemma letters (i : I) : ‖S.letter i t * u^L.degree i‖ ≤ B.weight i := by
  rw [letter,norm_mul,norm_mul,norm_mul]
  refine ((mul_le_of_le_one_right (by positivity) (h.power _)).trans
    (mul_le_of_le_one_right (by positivity) (h.right_exp _))).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (left_exp (h.early.left i))).trans (B.fit_one hg i)
lemma field_sum : HasSum (fun i => S.letter i t*u^L.degree i) (S.field t u) :=
  (B.sum.of_norm_bounded (h.letters hg)).hasSum
lemma field_bound : ‖S.field t u‖ ≤ 1 :=
  ((h.field_sum hg).norm_le_of_bounded B.sum.hasSum (h.letters hg)).trans B.small.le
lemma gain_bound (w : List I) : ‖S.gain w t‖*(L.size w:ℝ) ≤ B.weightOf w := by
  obtain ⟨_,ha⟩ := h.axis
  have he := left_exp (h.early.charge w)
  have hm := margin_pos A
  have hi := ha.kernel w
  rw [gain,factor,norm_mul,norm_mul]
  refine le_trans ?_ (B.bounds hg w)
  gcongr
  · exact mul_le_of_le_one_right (norm_nonneg _) he
  exact hi.trans (by gcongr; exact B.large)
lemma read_bound (w : List I) : ‖S.read w t u‖ ≤ B.weightOf w := by
  rw [read,norm_mul]
  exact (mul_le_mul_of_nonneg_left ((h.power _).trans (Nat.one_le_cast.mpr (L.one_size w))) (norm_nonneg _)).trans
    (h.gain_bound hg w)
lemma deriv_bound (w : List I) : ‖S.deriv w t u‖ ≤ B.weightOf w := by
  rw [deriv,norm_mul,norm_mul,Complex.norm_natCast]
  exact ((mul_le_of_le_one_right (by positivity) (h.power _)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.size_order w)) (norm_nonneg _))).trans (h.gain_bound hg w)
lemma loss_bound (w : List I) : ‖S.loss w t u‖ ≤ B.weightOf w := by
  cases w with
  | nil => simpa using B.wpos []
  | cons i w =>
    rw [cancellation,norm_mul,B.wcons,mul_comm (B.weight i)]
    exact mul_le_mul (h.deriv_bound hg w) (h.letters hg i) (norm_nonneg _) (B.wpos _)
lemma product (w : List I) : ‖S.deriv w t u * S.field t u‖ ≤ B.weightOf w := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.field_bound hg)).trans (h.deriv_bound hg w)
theorem zero : (∑' w, (S.deriv w t u * S.field t u - S.loss w t u)) = 0 := by
  have h₁ := B.summable.of_norm_bounded (h.product hg)
  have h₂ := B.summable.of_norm_bounded (h.loss_bound hg)
  rw [h₁.tsum_sub h₂,← tsum_cons h₂ (S.loss_nil t u),sub_eq_zero]
  exact tsum_congr fun w => by simp_rw [cancellation]; rw [tsum_mul_left]; rfl
end Site
end Mode
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Site
section -- module Hilbert16.Transfer.Clusters.Actual
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Mode
variable {L : Letters I} (S : Mode L)
variable {A M : ℝ} {t u : ℂ}
variable {B : L.Budget A M} {z c : ℝ} {f : ℝ → ℂ}
theorem endpoint_eq (hg : B.Fits S.g) (hp : L.Positive (height c) A) (hz : S.z = z) (hc : S.c = c)
    (hpos : 0 ≤ z) (hb : ∀ t ∈ Icc 0 z, ‖f t‖ ≤ 1) (hf : ContinuousOn f (Icc 0 z))
    (hd : ∀ t ∈ Ioo 0 z, HasDerivAt f (S.field t (f t)-value L.damp S.c*f t) t) :
    S.endpt (f 0) = f z := by
  let g := fun w (t : ℝ) => S.read w t (f t)
  let v := fun w (t : ℝ) => S.deriv w t (f t)*S.field t (f t)-S.loss w t (f t)
  have hs (t) (ht : t ∈ Icc 0 z) : S.Site A t (f t) := Site.real hc hz B.pos hp ht (hb _ ht)
  have hu (w) : ContinuousOn (g w) (Icc 0 z) := by
    have he : Continuous (S.gain w) := continuous_iff_continuousAt.mpr fun u => (S.gain_deriv w u).continuousAt
    exact (he.comp Complex.continuous_ofReal).continuousOn.mul (hf.pow _)
  have hi : ContinuousOn (fun t => ∑' w, g w t) (Icc 0 z) :=
    continuousOn_tsum hu B.summable fun w t ht => (hs _ ht).read_bound hg w
  have hk (t) (ht : t ∈ Ioo 0 z) : HasDerivAt (fun t => ∑' w, g w t) 0 t := by
    have h' := hs t (Ioo_subset_Icc_self ht)
    have ha : HasDerivAt (fun t => ∑' w, g w t) (∑' w, v w t) t := by
      refine hasDerivAt_tsum_of_isPreconnected (B.summable.add B.summable) isOpen_Ioo isPreconnected_Ioo
        (fun w s hs => S.read_deriv (hd s hs) w) ?_ ht (B.summable.of_norm_bounded (h'.read_bound hg)) ht
      intro w s he
      have hl := hs s (Ioo_subset_Icc_self he)
      exact (norm_sub_le _ _).trans (add_le_add (hl.product hg w) (hl.loss_bound hg w))
    exact ha.congr_deriv (h'.zero hg)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpos hi hk intervalIntegrable_const
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at he
  have hh : ∑' w, g w z = f z := by
    simp [g,← hz,terminal]
  simpa [endpt,g] using he.symm.trans hh
theorem normalized (hg : B.Fits S.g) (hp : L.Positive (height c) A) (hz : S.z = z) (hc : S.c = c)
    (hpos : 0 < z) (hb : ∀ t : Time, ‖f t‖ ≤ 1)
    (hd : ∀ t : Time, HasDerivAt f (z*(S.field (z*(t:ℝ)) (f t)-value L.damp S.c*f t)) (t:ℝ)) :
    S.endpt (f 0) = f 1 := by
  let u (t : ℝ) (ht : t ∈ Icc 0 z) : Time := ⟨t/z,div_nonneg ht.1 hpos.le,(div_le_one hpos).mpr ht.2⟩
  have he (t) (ht : t ∈ Icc 0 z) :
      HasDerivAt (fun t => f (t/z)) (S.field t (f (t/z))-value L.damp S.c*f (t/z)) t := by
    have hi := (hd (u t ht)).scomp_of_eq t ((hasDerivAt_id' t).div_const z) rfl
    refine hi.congr_deriv ?_
    have hn := Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [u,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_inv,mul_div_cancel₀ _ hn,one_div,inv_mul_cancel_left₀ hn]
  have hi := S.endpoint_eq hg hp hz hc hpos.le (fun t ht => hb (u t ht))
    (fun t ht => (he t ht).continuousAt.continuousWithinAt) (fun t ht => he t (Ioo_subset_Icc_self ht))
  simpa [hpos.ne'] using hi
end Mode
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Actual
section -- module Hilbert16.Transfer.Clusters.Family
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
public structure Family (L : Letters I) (J : Set Y) where
  A : ℝ
  M : ℝ
  B : L.Budget A M
  g : Y → I → ℂ
  u : Y → ℂ
  openJ : IsOpen J
  hg : ∀ i, AnalyticOnNhd ℂ (fun y => g y i) J
  hu : AnalyticOnNhd ℂ u J
  fits : ∀ y ∈ J, B.Fits (g y)
  small : ∀ y ∈ J, ‖u y‖ ≤ 1
namespace Family
variable (F : Family L J) {y : Y}
public def mode (x : (ℂ × ℂ) × Y) : Mode L := ⟨F.g x.2,x.1.1,x.1.2⟩
public def endpt (x : (ℂ × ℂ) × Y) := (F.mode x).endpt (F.u x.2)
public def amp (w : List I) (y : Y) := L.coeff (F.g y) w * (F.u y)^L.order w
lemma term (x : (ℂ × ℂ) × Y) (w : List I) :
    (F.mode x).read w 0 (F.u x.2) = F.amp w x.2 * kernel (L.costs w) x.1 := by
  rw [Mode.initial]
  unfold amp mode
  ring
lemma eq_sum (x : (ℂ × ℂ) × Y) :
    F.endpt x = ∑' w, F.amp w x.2 * kernel (L.costs w) x.1 := tsum_congr (F.term x)
lemma amp_hol (hy : y ∈ J) (w : List I) : AnalyticAt ℂ (F.amp w) y := by
  have ht : AnalyticAt ℂ (fun y => L.coeff (F.g y) w) y := by
    induction w with
    | nil => exact analyticAt_const
    | cons i w ih => exact (analyticAt_const.mul (F.hg i _ hy)).mul ih
  exact ht.mul ((F.hu _ hy).fun_pow _)
lemma amp_bound (hy : y ∈ J) (w : List I) :
    ‖F.amp w y‖*(F.M^w.length/w.length.factorial) ≤ F.B.weightOf w := by
  have hp := F.B.mpos
  rw [amp,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (F.B.bound (F.fits _ hy) _)
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (F.small _ hy))
lemma term_bound (hy : y ∈ J) {T : ℝ} (he : L.Axis c z F.A T) (w : List I) :
    ‖F.amp w y * kernel (L.costs w) (c,z)‖ ≤ F.B.weightOf w := by
  rw [← F.term ((c,z),y) w]
  exact (Mode.Site.initial (S := F.mode ((c,z),y)) he (F.small y hy)).read_bound (F.fits y hy) w
theorem sums (hy : y ∈ J) {T : ℝ} (he : L.Axis c z F.A T) :
    HasSum (fun w => F.amp w y*kernel (L.costs w) (c,z)) (F.endpt ((c,z),y)) := by
  rw [F.eq_sum]
  exact (F.B.summable.of_norm_bounded (F.term_bound hy he)).hasSum
theorem norm (hy : y ∈ J) {T : ℝ} (he : L.Axis c z F.A T) :
    ‖F.endpt ((c,z),y)‖ ≤ ∑' w, F.B.weightOf w :=
  (F.sums hy he).norm_le_of_bounded F.B.summable.hasSum (F.term_bound hy he)
public def domain := interior {x : ℂ × ℂ | ∃ T, L.Axis x.1 x.2 F.A T}
theorem analytic : AnalyticOnNhd ℂ F.endpt (F.domain ×ˢ J) := by
  have eq : F.endpt = fun x => ∑' w, F.amp w x.2*kernel (L.costs w) x.1 := funext F.eq_sum
  rw [eq]
  refine AnalyticSeries.on_open (isOpen_interior.prod F.openJ) F.B.summable
    (fun w x hx => ((F.amp_hol hx.2 w).comp analyticAt_snd).mul ((entire _ _).comp analyticAt_fst)) ?_
  intro w x hx
  obtain ⟨T,he⟩ := interior_subset hx.1
  exact F.term_bound hx.2 he w
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Family
section -- module Hilbert16.Transfer.Clusters.Pivot
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
public def Flat (l : List Charge) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1
public structure Pivot (l : List Charge) where
  low : Charge
  high : Charge
  tail : List Charge
  perm : l.Perm (low::high::tail)
  lt : low.1 < high.1
  min : ∀ a ∈ l, low.1 ≤ a.1
  max : ∀ a ∈ l, a.1 ≤ high.1
public def pivot (h : ¬Flat l) : Pivot l := by
  classical
  apply Classical.choice
  have hl : l.toFinset.Nonempty := by
    cases l with
    | nil => simp [Flat] at h
    | cons v w => simp
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image l.toFinset Prod.fst hl
  obtain ⟨b,hb,hM⟩ := Finset.exists_max_image l.toFinset Prod.fst hl
  simp only [List.mem_toFinset] at ha hb hm hM
  have hh : a.1 < b.1 := by
    by_contra! e
    exact h fun u hu v hv => le_antisymm ((hM u hu).trans (e.trans (hm v hv))) ((hM v hv).trans (e.trans (hm u hu)))
  obtain ⟨k,hk⟩ := separate ha hb (fun h => hh.ne (congrArg Prod.fst h.symm))
  exact ⟨⟨a,b,k,hk,hh,hm,hM⟩⟩
namespace Pivot
variable (p : Pivot l)
lemma low_mem : p.low ∈ l := p.perm.mem_iff.mpr (by simp)
lemma high_mem : p.high ∈ l := p.perm.mem_iff.mpr (by simp)
lemma length : l.length = p.tail.length+2 := p.perm.length_eq
lemma short (a : Charge) : (a::p.tail).length < l.length := by rw [p.length,List.length_cons]; omega
lemma left : (p.low::p.tail).Subperm l :=
  (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)).subperm.trans p.perm.symm.subperm
lemma right : (p.high::p.tail).Subperm l := List.subperm_cons_self.trans p.perm.symm.subperm
public def den (c : ℂ) := value p.high c - value p.low c
public def cut (c : ℂ) (f : List Charge → ℂ) := (f (p.low::p.tail)-f (p.high::p.tail))/p.den c
lemma identity (he : p.den c ≠ 0) : kernel l (c,z) = p.cut c (fun k => kernel k (c,z)) := by
  rw [cut,eq_div_iff he,mul_comm,Cluster.perm p.perm]
  exact delete _ _ _ _ _
end Pivot
open scoped Classical in
public def projector (q : List Charge) (c : ℂ) (l : List Charge) : ℂ :=
  if h : Flat l then if l=q then 1 else 0
  else let p := pivot h
       (projector q c (p.low::p.tail)-projector q c (p.high::p.tail))/p.den c
termination_by l.length
decreasing_by all_goals apply Pivot.short
lemma flat_eq (q : List Charge) (c : ℂ) (h : Flat l) :
    projector q c l = if l=q then 1 else 0 := by rw [projector,dif_pos h]
lemma split_eq (q : List Charge) (c : ℂ) (h : ¬Flat l) :
    projector q c l = (pivot h).cut c (projector q c) := by rw [projector,dif_neg h]; rfl
lemma projector_zero (q : List Charge) (c : ℂ) (he : ¬q.Subperm l) : projector q c l = 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases h : Flat l
    · rw [flat_eq q c h,if_neg (by rintro rfl; exact he (.refl _))]
    let p := pivot h
    rw [split_eq q c h]
    change p.cut _ _ = _
    rw [Pivot.cut,ih _ (p.short _) (fun hv => he (hv.trans p.left)),
      ih _ (p.short _) (fun hv => he (hv.trans p.right)),sub_self,zero_div]
public def residue (s : Finset (List Charge)) (c z : ℂ) (l : List Charge) :=
  kernel l (c,z) - ∑ q ∈ s, projector q c l * kernel q (c,z)
lemma residue_flat {s : Finset (List Charge)} (he : l ∈ s) (h : Flat l) :
    residue s c z l = 0 := by simp [residue,flat_eq _ _ h,he]
lemma residue_split {s : Finset (List Charge)} (h : ¬Flat l) (he : (pivot h).den c ≠ 0) :
    residue s c z l = (pivot h).cut c (residue s c z) := by
  unfold residue
  rw [(pivot h).identity he]
  simp only [split_eq _ c h,Pivot.cut,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib]
  ring
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Pivot
section -- module Hilbert16.Transfer.Clusters.Rates
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
public structure Rates (A : ℝ) where
  S : AddSubmonoid Charge
  K : ℝ
  pos : 0 < A
  one : 1 ≤ K
  curve : ∀ a ∈ S, |a.2| ≤ K*a.1
  finite : ∀ H : ℝ, {a ∈ S | a.1 ≤ H}.Finite
lemma finite_words {S : Set I} (hS : S.Finite) (n : ℕ) :
    {w : List I | w.length ≤ n ∧ ∀ i ∈ w, i ∈ S}.Finite := by
  induction n with
  | zero => exact (finite_singleton []).subset (by intro w hw; simpa using hw.1)
  | succ n ih =>
    apply ((hS.image2 List.cons ih).insert []).subset
    rintro (_|⟨i,w⟩) ⟨hn,h⟩
    · simp
    exact Or.inr ⟨i,h _ (by simp),w,⟨by simpa using hn,fun j hj => h _ (by simp [hj])⟩,rfl⟩
namespace Rates
variable {A : ℝ} (R : Rates A)
lemma kpos : 0 < R.K := zero_lt_one.trans_le R.one
lemma nonneg (ha : a ∈ R.S) : 0 ≤ a.1 :=
  (mul_nonneg_iff_of_pos_left R.kpos).mp ((abs_nonneg _).trans (R.curve a ha))
public structure Legal (l : List Charge) : Prop where
  mem : ∀ a ∈ l, a ∈ R.S
  spread : ∀ a k, (a::k).Subperm l → ∃ u ∈ a::k, 2*A*k.length ≤ u.1
  nonempty : l ≠ []
variable {R}
lemma legal_word {L : Letters I} (h : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    R.Legal (L.costs w) := by
  refine ⟨h.costs w,fun a k hk => ?_,List.cons_ne_nil _ _⟩
  obtain ⟨u,hu,hv⟩ := hp.spread w a k hk
  change 2*A*k.length ≤ (value u 0).re at hv
  exact ⟨u,hu,by simpa [value] using hv⟩
lemma Legal.restrict (h : R.Legal l) (hk : k.Subperm l) (h' : k ≠ []) : R.Legal k :=
  ⟨fun a ha => h.mem a (hk.subset ha),fun a r hr => h.spread a r (hr.trans hk),h'⟩
lemma Legal.left (h : R.Legal l) (p : Pivot l) : R.Legal (p.low::p.tail) :=
  h.restrict p.left (List.cons_ne_nil _ _)
lemma Legal.right (h : R.Legal l) (p : Pivot l) : R.Legal (p.high::p.tail) :=
  h.restrict p.right (List.cons_ne_nil _ _)
lemma Legal.high (h : R.Legal l) (p : Pivot l) : 2*A*((p.tail.length:ℝ)+1) ≤ p.high.1 := by
  obtain ⟨u,hu,hv⟩ := h.spread _ _ p.perm.symm.subperm
  simpa using hv.trans (p.max _ (p.perm.mem_iff.mpr hu))
public def key (l : List Charge) := (l.headD 0).1
public def order (l : List Charge) := l.length-1
lemma same (h : Flat l) (ha : a ∈ l) : a.1 = key l := by
  cases l with
  | nil => simp at ha
  | cons b k => exact h _ ha b List.mem_cons_self
lemma Legal.key (h : R.Legal l) : ∃ a ∈ l, a.1 = key l := by
  cases l with
  | nil => exact (h.nonempty rfl).elim
  | cons b k => exact ⟨b,List.mem_cons_self,rfl⟩
lemma Legal.bound (h : R.Legal l) (hf : Flat l) : 2*A*order l ≤ Rates.key l := by
  cases l with
  | nil => exact (h.nonempty rfl).elim
  | cons b k =>
    obtain ⟨u,hu,hv⟩ := h.spread _ _ (.refl _)
    exact hv.trans_eq (same hf hu)
variable (R)
public def leaves (H : ℝ) := {l : List Charge | R.Legal l ∧ Flat l ∧ key l ≤ H}
theorem finite_leaves (H : ℝ) : (R.leaves H).Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt (H/(2*A))
  refine (finite_words (R.finite H) (n+1)).subset fun w hw => ?_
  obtain ⟨hl,hf,hk⟩ := hw
  have h := (hl.bound hf).trans hk
  have hp := R.pos
  have he : (order w:ℝ) < n := (lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mpr (by linarith)) hn)
  have ht : order w < n := Nat.cast_lt.mp he
  exact ⟨by unfold order at ht; omega,fun i hi => ⟨hl.mem i hi,(same hf hi).le.trans hk⟩⟩
public def cut (H : ℝ) := (R.finite_leaves H).toFinset
@[simp] lemma mem_cut (H : ℝ) (u) : u ∈ R.cut H ↔ R.Legal u ∧ Flat u ∧ key u ≤ H := Set.Finite.mem_toFinset _
end Rates
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Rates
section -- module Hilbert16.Transfer.Clusters.Zone
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Rates
variable {A : ℝ} (R : Rates A)
public def Zone (c z : ℂ) := 0 < z.re ∧ R.K*‖c‖ < 1/4 ∧ R.K*|(c*z).re| < z.re/4 ∧ ‖z‖ < Real.exp (z.re*A/16)
lemma open_zone : IsOpen {w : ℂ × ℂ | R.Zone w.1 w.2} := by
  have he : Continuous (fun w : ℂ × ℂ => w.2.re) := Complex.continuous_re.comp continuous_snd
  exact (isOpen_lt continuous_const he).inter ((isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_const).inter
    ((isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_fst.mul continuous_snd)).abs) (he.div_const _)).inter
    (isOpen_lt continuous_snd.norm (Real.continuous_exp.comp ((he.mul continuous_const).div_const _)))))
lemma error (ha : a ∈ R.S) (hc : R.K*‖c‖ ≤ 1/4) : ‖value a c-a.1‖ ≤ a.1/4 := by
  rw [value,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right (R.curve _ ha) (norm_nonneg c),
    mul_le_mul_of_nonneg_right hc (R.nonneg ha)]
lemma limits (ha : a ∈ R.S) (hc : R.K*‖c‖ ≤ 1/4) :
    3*a.1/4 ≤ height c a ∧ ‖value a c‖ ≤ 5*a.1/4 := by
  have h := R.error ha hc
  have h' := (Complex.abs_re_le_norm (value a c-a.1)).trans h
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at h'
  have hn := norm_sub_norm_le (value a c) (a.1:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (R.nonneg ha)] at hn
  change 3*a.1/4 ≤ (value a c).re ∧ _
  exact ⟨by linarith [h'.1],by linarith⟩
variable {R} (hv : R.Zone c z)
include hv
lemma Zone.lower (ha : a ∈ R.S) : a.1*z.re/2 ≤ total a c z := by
  have hu : |a.2*(c*z).re| ≤ a.1*(z.re/4) := by
    rw [abs_mul]
    have ht := mul_le_mul_of_nonneg_right (R.curve _ ha) (abs_nonneg (c*z).re)
    nlinarith only [ht,mul_le_mul_of_nonneg_right hv.2.2.1.le (R.nonneg ha)]
  rw [total,value,add_mul,mul_assoc,Complex.add_re,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [(abs_le.mp hu).1,mul_nonneg (R.nonneg ha) hv.1.le]
lemma Zone.angle (ha : a ∈ R.S) : z.re/4*‖value a c‖ ≤ total a c z := by
  have hm := (R.limits ha hv.2.1.le).2
  linarith [hv.lower ha,mul_le_mul_of_nonneg_left hm hv.1.le,mul_nonneg (R.nonneg ha) hv.1.le]
lemma Zone.size : ‖z‖ ≤ margin A*Real.exp (z.re/4*A/4) := by
  rw [show z.re/4*A/4=z.re*A/16 by ring]
  exact hv.2.2.2.le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (margin_ge A))
lemma Zone.first (ha : a ∈ R.S) : height 0 a / 2 ≤ height c a := by
  have ht := (R.limits ha hv.2.1.le).1
  change (value a 0).re/2 ≤ _
  simp only [value,mul_zero,add_zero,Complex.ofReal_re]
  linarith [R.nonneg ha]
theorem Zone.cone (h : R.Legal l) : Cone c z A (z.re/4) l := by
  refine ⟨R.pos,by linarith [hv.1],hv.size,fun a ha => hv.angle (h.mem _ ha),?_⟩
  intro a k hk
  obtain ⟨u,hu,he⟩ := h.spread _ _ hk
  have ht := (R.limits (h.mem _ (hk.subset hu)) hv.2.1.le).1
  change _ ≤ (value u c).re at ht
  exact ⟨u,hu,by linarith [R.nonneg (h.mem _ (hk.subset hu)),(le_abs_self _).trans (Complex.abs_re_le_norm (value u c))]⟩
theorem Zone.axis {L : Letters I} (h : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) :
    L.Axis c z A (z.re/4) := by
  refine ⟨R.pos,by linarith [hv.1],hv.size,⟨hv.angle h.damp,fun i => hv.angle (h.left i),fun i => hv.angle (h.right i)⟩,
    ⟨by linarith [hv.first h.damp,hp.damp],fun i => by linarith [hv.first (h.left i),hp.left i],
    fun i => by linarith [hv.first (h.right i),hp.right i],?_⟩⟩
  intro i
  linarith [hv.first (h.left i),hv.first (h.right i),hp.fast i]
end Rates
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Zone
section -- module Hilbert16.Transfer.Clusters.Guard
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Rates
variable {A : ℝ} (R : Rates A)
lemma gap (hl : R.Legal l) (p : Pivot l) (hc : R.K*‖c‖ ≤ 1/4)
    (hp : 8*p.low.1 ≤ p.high.1) : A*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖ := by
  have hi := hl.mem _ p.high_mem
  have hj := hl.mem _ p.low_mem
  have ht := (R.limits hi hc).1
  change _ ≤ (value p.high c).re at ht
  have h' := (le_abs_self _).trans (Complex.abs_re_le_norm (value p.high c))
  unfold Pivot.den
  linarith [hl.high p,(R.limits hj hc).2,norm_sub_norm_le (value p.high c) (value p.low c),R.nonneg hj]
lemma finite_gaps (H D : ℝ) : ∃ B ≥ (1:ℝ), ∀ᶠ c in 𝓝 (0:ℂ),
    ∀ a ∈ R.S, ∀ b ∈ R.S, a.1 < b.1 → b.1 ≤ H → D ≤ ‖value b c-value a c‖*B := by
  let S := {a ∈ R.S | a.1 ≤ H}
  have hs := R.finite H
  have ht : ∀ᶠ B : ℝ in atTop, ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → D < ‖value b 0-value a 0‖*B := by
    apply hs.eventually_all.mpr
    intro a _
    apply hs.eventually_all.mpr
    intro b _
    by_cases h : a.1 < b.1
    · have hi : 0 < ‖value b 0-value a 0‖ := by
        simp only [value,mul_zero,add_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h.le)]
        linarith
      exact ((tendsto_id.const_mul_atTop hi).eventually_gt_atTop D).mono fun _ h _ => h
    exact .of_forall (fun _ hp => (h hp).elim)
  obtain ⟨B,hB,ht⟩ := ((eventually_ge_atTop 1).and ht).exists
  have he : ∀ᶠ c in 𝓝 (0:ℂ), ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → D ≤ ‖value b c-value a c‖*B := by
    refine hs.eventually_all.mpr fun a ha => hs.eventually_all.mpr fun b hb => ?_
    by_cases h : a.1 < b.1
    · have hc := ((analytic_value b 0).sub (analytic_value a 0)).continuousAt.norm.mul_const B
      exact (continuousAt_const.eventually_lt hc (ht a ha b hb h)).mono fun _ h _ => h.le
    exact .of_forall (fun _ hp => (h hp).elim)
  exact ⟨B,hB,he.mono (fun _ h _ ha _ hb hl hm => h _ ⟨ha,hl.le.trans hm⟩ _ ⟨hb,hm⟩ hl)⟩
public structure Guard (H : ℝ) where
  radius : ℝ
  pos : 0 < radius
  bonus : ℝ
  large : 1 ≤ bonus
  N : ℕ
  safe : ∀ {c l}, ‖c‖ < radius → R.Legal l → ∀ p : Pivot l, p.low.1 ≤ H →
    2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖ * margin A * (if p.tail.length < N then bonus else 1)
theorem guard (H : ℝ) : Nonempty (R.Guard H) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8*H/(2*A))
  obtain ⟨B,hB,hs⟩ := R.finite_gaps (8*H) (2*N)
  have hA := R.pos
  have hc : ∀ᶠ c in 𝓝 (0:ℂ), R.K*‖c‖ < 1/4 :=
    (continuousAt_const.mul continuous_norm.continuousAt).eventually_lt continuousAt_const (by simp)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hc.and hs)
  refine ⟨⟨r,hr,B,hB,N,?_⟩⟩
  intro c l hc hl p hv
  obtain ⟨hc,hs⟩ := h (y := c) (by simpa using hc)
  by_cases ht : p.high.1 ≤ 8*H
  · have he := hs _ (hl.mem _ p.low_mem) _ (hl.mem _ p.high_mem) p.lt ht
    have hi : ((p.tail.length:ℝ)+1) < N :=
      lt_of_le_of_lt ((le_div_iff₀ (by positivity)).mpr (by linarith [hl.high p])) hN
    rw [if_pos (by exact_mod_cast (by linarith : (p.tail.length:ℝ) < N))]
    change 2*N ≤ ‖p.den c‖*B at he
    calc
      _ ≤ ‖p.den c‖*B := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) (margin_ge A)) (by linarith)
  have hi := R.gap hl p hc.le (by linarith)
  have hm : 2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖ * margin A := by
    calc
      _ ≤ (A*((p.tail.length:ℝ)+1))*(4/A) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul hi (le_max_right _ _) (by positivity) (norm_nonneg _)
  exact hm.trans (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (margin_pos _).le) (by split_ifs <;> linarith))
end Rates
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Guard
section -- module Hilbert16.Transfer.Clusters.Project
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Rates
variable {A : ℝ} (R : Rates A)
namespace Guard
variable {R} {H C : ℝ} (G : R.Guard H)
public def norming (n : ℕ) := G.bonus^(min n G.N) * (margin A^n/n.factorial)
public def constant := G.bonus^G.N
lemma one : 1 ≤ G.constant := one_le_pow₀ G.large
lemma base (n) : margin A^n/n.factorial ≤ G.norming n :=
  le_mul_of_one_le_left (div_nonneg (pow_nonneg (margin_pos _).le _) (by positivity)) (one_le_pow₀ G.large)
lemma upper {M : ℝ} (hM : margin A ≤ M) (n) : G.norming n ≤ G.constant*(M^n/n.factorial) := by
  have hA := margin_pos A
  have hp := G.large
  unfold norming constant
  gcongr
  exact min_le_right _ _
lemma norming_pos (n) : 0 < G.norming n := by
  have := margin_pos A
  exact (lt_of_lt_of_le (by positivity) (G.base n))
lemma step (n : ℕ) : G.norming (n+1) =
    G.norming n * margin A * (if n < G.N then G.bonus else 1) / ((n:ℝ)+1) := by
  simp only [norming,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs with h
  · rw [min_eq_left (by omega),min_eq_left h.le,pow_succ,← div_div]
    ring
  rw [min_eq_right (by omega),min_eq_right (by omega),← div_div]
  ring
variable (hc : ‖c‖ < G.radius)
include hc
lemma nonzero (hl : R.Legal l) (p : Pivot l) (hm : p.low.1 ≤ H) : p.den c ≠ 0 := by
  have h := G.safe hc hl p hm
  intro he
  simp only [he,norm_zero,zero_mul] at h
  linarith [Nat.cast_nonneg (α := ℝ) p.tail.length]
lemma bound_cut (hl : R.Legal l) (p : Pivot l) (hm : p.low.1 ≤ H) {f : List Charge → ℂ}
    (ha : ‖f (p.low::p.tail)‖ ≤ C*G.norming p.tail.length)
    (hb : ‖f (p.high::p.tail)‖ ≤ C*G.norming p.tail.length) :
    ‖p.cut c f‖ ≤ C*G.norming (order l) := by
  have hp := norm_pos_iff.mpr (G.nonzero hc hl p hm)
  have hv := G.safe hc hl p hm
  rw [Pivot.cut,norm_div,div_le_iff₀ hp,show order l = p.tail.length+1 by unfold order; rw [p.length]; omega,G.step]
  refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans ?_)
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans ha)]
omit hc in
lemma low (p : Pivot l) (hk : k ∈ R.cut H) (hm : k.Subperm l) : p.low.1 ≤ H := by
  obtain ⟨hl,_,ht⟩ := (R.mem_cut _ _).mp hk
  obtain ⟨a,ha,he⟩ := hl.key
  exact (p.min a (hm.subset ha)).trans (he.le.trans ht)
theorem project (hl : R.Legal l) (hk : k ∈ R.cut H) :
    AnalyticAt ℂ (fun c => projector k c l) c ∧ ‖projector k c l‖ ≤ (order k).factorial * G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    have hpos := G.norming_pos (order l)
    by_cases he : k.Subperm l
    swap
    · simp only [projector_zero k _ he,norm_zero]
      exact ⟨analyticAt_const,by positivity⟩
    by_cases hf : Flat l
    · simp only [flat_eq _ _ hf]
      refine ⟨analyticAt_const,?_⟩
      split_ifs with h
      · subst l
        rw [norm_one]
        have hp := (Nat.cast_pos.mpr (order k).factorial_pos : 0 < ((order k).factorial:ℝ))
        have hu := mul_le_mul_of_nonneg_left (G.base (order k)) hp.le
        rw [mul_div_cancel₀ _ hp.ne'] at hu
        exact (one_le_pow₀ (margin_ge A)).trans hu
      rw [norm_zero]; positivity
    let p := pivot hf
    have ha := ih _ (p.short _) (hl.left p)
    have hb := ih _ (p.short _) (hl.right p)
    have hm := low p hk he
    simp only [split_eq _ _ hf]
    refine ⟨(ha.1.sub hb.1).div ((analytic_value p.high _).sub (analytic_value p.low _)) (G.nonzero hc hl p hm),?_⟩
    exact G.bound_cut hc hl p hm ha.2 hb.2
end Guard
end Rates
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Project
section -- module Hilbert16.Transfer.Clusters.Remainder
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Rates
variable {A : ℝ} (R : Rates A)
namespace Guard
variable {R} {H C : ℝ} (G : R.Guard H)
variable (h : R.Zone c z)
lemma above (_hl : R.Legal l) (hv : ∀ a ∈ l, H < a.1) :
    residue (R.cut H) c z l = kernel l (c,z) := by
  rw [residue,Finset.sum_eq_zero,sub_zero]
  intro k hk
  have he : ¬ k.Subperm l := by
    intro he
    obtain ⟨hu,_,hh⟩ := (R.mem_cut _ _).mp hk
    obtain ⟨b,hb,hv'⟩ := hu.key
    exact (hv b (he.subset hb)).not_ge (hv'.le.trans hh)
  rw [projector_zero k _ he,zero_mul]
include h
lemma above_bound (hl : R.Legal l) (hv : ∀ a ∈ l, H < a.1) :
    ‖residue (R.cut H) c z l‖ ≤ Real.exp (-H*z.re/4)*G.norming (order l) := by
  rw [above hl hv]
  cases l with
  | nil => exact (hl.nonempty rfl).elim
  | cons a l =>
    have ht (u) (hu : u ∈ a::l) : H*z.re/2 ≤ total u c z :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hv _ hu).le h.1.le) (by norm_num)).trans
        (h.lower (hl.mem u hu))
    have he := (h.cone hl).factorial ht
    rw [show -(H*z.re/2)/2=-H*z.re/4 by ring,mul_div_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_left (G.base _) (Real.exp_pos _).le)
theorem error (hc : ‖c‖ < G.radius) (hl : R.Legal l) :
    ‖residue (R.cut H) c z l‖ ≤ Real.exp (-H*z.re/4)*G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases he : ∀ a ∈ l, H < a.1
    · exact G.above_bound h hl he
    push Not at he
    obtain ⟨a,ha,ha'⟩ := he
    by_cases hf : Flat l
    · have hv : l ∈ R.cut H := (R.mem_cut _ _).mpr ⟨hl,hf,(same hf ha).symm.le.trans ha'⟩
      rw [residue_flat hv hf,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (G.norming_pos _).le
    let p := pivot hf
    have hm := (p.min a ha).trans ha'
    rw [residue_split hf (G.nonzero hc hl p hm)]
    exact G.bound_cut hc hl p hm (ih _ (p.short _) (hl.left p)) (ih _ (p.short _) (hl.right p))
end Guard
end Rates
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Remainder
section -- module Hilbert16.Transfer.Clusters.Extract
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
variable (F : Family L J) {y : Y}
variable {R : Rates F.A}
public structure Admits (R : Rates F.A) : Prop where
  letters : L.Generators R.S
  positive : L.Positive (height 0) (2*F.A)
public def component (k : List Charge) (w : List I) (p : ℂ × Y) := F.amp w p.2 * projector k p.1 (L.costs w)
public def coefficient (k : List Charge) (p : ℂ × Y) := ∑' w, F.component k w p
public def truncate (R : Rates F.A) (H : ℝ) (x : (ℂ × ℂ) × Y) :=
  ∑ k ∈ R.cut H, F.coefficient k (x.1.1,x.2)*kernel k x.1
namespace Admits
variable {F} (h : F.Admits R)
include h
lemma legal (w) : R.Legal (L.costs w) := Rates.legal_word h.letters h.positive w
lemma domain (hz : R.Zone c z) : (c,z) ∈ F.domain := by
  refine mem_interior_iff_mem_nhds.mpr ((R.open_zone.eventually_mem hz).mono fun p hp => ?_)
  exact ⟨_,hp.axis h.letters h.positive⟩
lemma endpoint (hz : R.Zone c z) (hy : y ∈ J) :
    AnalyticAt ℂ F.endpt ((c,z),y) ∧ ‖F.endpt ((c,z),y)‖ ≤ ∑' w, F.B.weightOf w :=
  ⟨F.analytic _ ⟨h.domain hz,hy⟩,F.norm hy (hz.axis h.letters h.positive)⟩
variable {H : ℝ} (G : R.Guard H)
include G
omit h in
lemma weighted (hy : y ∈ J) (w : List I) {C : ℝ} (hC : 0 ≤ C) {v : ℂ}
    (hv : ‖v‖ ≤ C*G.norming (Rates.order (L.costs w))) :
    ‖F.amp w y * v‖ ≤ (C*G.constant)*F.B.weightOf w := by
  have he : Rates.order (L.costs w) = w.length := by simp [Rates.order,Letters.costs]
  have hp := G.one
  rw [he] at hv
  rw [norm_mul]
  calc
    _ ≤ ‖F.amp w y‖*(C*(G.constant*(F.M^w.length/w.length.factorial))) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left (G.upper F.B.large _) hC)) (norm_nonneg _)
    _ = (C*G.constant)*(‖F.amp w y‖*(F.M^w.length/w.length.factorial)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.amp_bound hy w) (by positivity)
lemma terms (hk : k ∈ R.cut H) (hc : ‖c‖ < G.radius) (hy : y ∈ J) (w : List I) :
    AnalyticAt ℂ (F.component k w) (c,y) ∧
    ‖F.component k w (c,y)‖ ≤ ((Rates.order k).factorial * G.constant) * F.B.weightOf w := by
  obtain ⟨ha,he⟩ := G.project hc (h.legal w) hk
  exact ⟨((F.amp_hol hy w).comp_of_eq (x := (c,y)) analyticAt_snd rfl).mul (ha.comp_of_eq analyticAt_fst rfl),
    weighted G hy w (by positivity) he⟩
theorem analytic (hk : k ∈ R.cut H) : AnalyticOnNhd ℂ (F.coefficient k) (Metric.ball 0 G.radius ×ˢ J) := by
  refine AnalyticSeries.on_open (Metric.isOpen_ball.prod F.openJ)
    (F.B.summable.mul_left ((Rates.order k).factorial*G.constant)) ?_ ?_
  · exact fun w _ hp => (h.terms G hk (mem_ball_zero_iff.mp hp.1) hp.2 w).1
  exact fun w _ hp => (h.terms G hk (mem_ball_zero_iff.mp hp.1) hp.2 w).2
theorem sums (hk : k ∈ R.cut H) (hc : ‖c‖ < G.radius) (hy : y ∈ J) :
    HasSum (fun w => F.component k w (c,y)) (F.coefficient k (c,y)) :=
  ((F.B.summable.mul_left _).of_norm_bounded (fun w => (h.terms G hk hc hy w).2)).hasSum
theorem estimate (hc : ‖c‖ < G.radius) (hy : y ∈ J) (hz : R.Zone c z) :
    ‖F.endpt ((c,z),y) - F.truncate R H ((c,z),y)‖ ≤
      (G.constant*∑' w, F.B.weightOf w)*Real.exp (-H*z.re/4) := by
  have he := F.sums hy (hz.axis h.letters h.positive)
  have ha : HasSum (fun w => ∑ k ∈ R.cut H, F.component k w (c,y)*kernel k (c,z)) (F.truncate R H ((c,z),y)) :=
    hasSum_sum (fun k hk => (h.sums G hk hc hy).mul_right (kernel k (c,z)))
  have ht : HasSum (fun w => F.amp w y * residue (R.cut H) c z (L.costs w))
      (F.endpt ((c,z),y)-F.truncate R H ((c,z),y)) := by
    simpa only [residue,mul_sub,Finset.mul_sum,component,mul_assoc] using he.sub ha
  have hu (w) := weighted G hy w (Real.exp_pos _).le (G.error hz hc (h.legal w))
  exact (ht.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) hu).trans_eq (by ring)
end Admits
end Family
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Extract
section -- module Hilbert16.Transfer.Clusters.Compensation
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
theorem dilation {d u : ℂ} (f : Charge → Charge) (l : List Charge)
    (h : ∀ a ∈ l, value (f a) d = value a c * u) (z : ℂ) :
    kernel l (c,u*z) = u^Rates.order l * kernel (l.map f) (d,z) := by
  induction l generalizing z with
  | nil => simp [kernel]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hi (t) := ih (fun _ he => h _ (List.mem_cons_of_mem _ he)) t
    cases l with
    | nil => simp [Rates.order,ha,mul_assoc]
    | cons b l =>
      let k := b::l
      let F := fun t => kernel (a::k) (c,u*t)
      let G := fun t => u^k.length * kernel (f a::k.map f) (d,t)
      let T := fun t => u^k.length * kernel (k.map f) (d,t)
      have hf (t) : HasDerivAt F (T t-value (f a) d*F t) t := by
        refine ((differential a k c _).comp t ((hasDerivAt_id' t).const_mul u)).congr_deriv ?_
        unfold T F k
        rw [hi,ha,show Rates.order (b::l) = l.length from rfl,List.length_cons,pow_succ]
        ring
      have hg (t) : HasDerivAt G (T t-value (f a) d*G t) t := by
        exact ((differential (f a) (k.map f) d t).const_mul _).congr_deriv (by unfold G T; ring)
      exact uniqueness hf hg (by simp [F,G,k]) z
public def pure (a : Charge) : Charge := (0,a.2)
public def compensate (l : List Charge) (H : ℂ) := kernel (l.map pure) (H,1)
lemma compensate_hol (l : List Charge) (H : ℂ) : AnalyticAt ℂ (compensate l) H :=
  (entire (l.map pure) (H,1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
theorem compensated (hf : Flat l) (c z : ℂ) :
    kernel l (c,z) = Complex.exp (-(Rates.key l:ℂ)*z)*z^Rates.order l*compensate l (c*z) := by
  let a := (Rates.key l,(0:ℝ))
  have hk : (l.map pure).map (·+a) = l := by
    rw [List.map_map]
    have he : (l.map ((·+a) ∘ pure)) = l.map id := by
      refine List.map_congr_left fun u hu => ?_
      ext <;> simp [pure,a,Rates.same hf hu]
    rw [he,List.map_id]
  have hi := shift (l.map pure) a c z
  rw [hk,show value a c = Rates.key l by simp [a,value]] at hi
  have he := dilation (c := c) (d := c*z) (u := z) id (l.map pure) (fun b hb => ?_) 1
  · simp only [mul_one,List.map_id,Rates.order,List.length_map] at he
    rw [hi,he,mul_assoc]
    rfl
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
  simp [value,pure,mul_assoc]
lemma compensate_zero (l : List Charge) (hn : l ≠ []) :
    compensate l 0 = ((Rates.order l).factorial:ℂ)⁻¹ := by
  have he := dilation (d := (0:ℂ)) (c := 0) (u := 1) (fun _ => (0:Charge)) (l.map pure)
    (by intro b hb; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb; simp [value,pure]) 1
  have hl : (l.map pure).map (fun _ => (0:Charge)) = List.replicate (Rates.order l+1) 0 := by
    change (l.map pure).map (Function.const _ 0) = _
    rw [List.map_const,List.length_map]
    unfold Rates.order
    have := List.length_pos_of_ne_nil hn
    congr 1; omega
  rw [hl,repeated] at he
  simpa [compensate] using he
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Compensation
section -- module Hilbert16.Transfer.Clusters.Fractions
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
public structure Atom where
  exponent : ℝ
  degree : ℕ
  coeff : ℂ
public def Atom.read (a : Atom) (z : ℂ) := a.coeff*z^a.degree*Complex.exp (-(a.exponent:ℂ)*z)
public def totalAtoms (s : List Atom) (z : ℂ) := (s.map (fun a => a.read z)).sum
public def multiply (u : ℂ) (s : List Atom) := s.map (fun a => {a with coeff := u*a.coeff})
lemma total_append (a b : List Atom) (z : ℂ) :
    totalAtoms (a++b) z = totalAtoms a z + totalAtoms b z := by simp [totalAtoms]
lemma total_mul (u : ℂ) (s : List Atom) (z : ℂ) :
    totalAtoms (multiply u s) z = u * totalAtoms s z := by
  induction s with
  | nil => simp [totalAtoms,multiply]
  | cons b s ih =>
    change (u*b.coeff*z^b.degree*Complex.exp (-(b.exponent:ℂ)*z)) + totalAtoms (multiply u s) z =
      u*(b.read z + totalAtoms s z)
    rw [ih,Atom.read]; ring
theorem polynomial (l : List Charge) : ∃ s, ∀ z, kernel l (0,z) = totalAtoms s z := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hn : l = []
    · exact ⟨[],fun _ => by simp [hn,kernel,totalAtoms]⟩
    by_cases hf : Flat l
    · refine ⟨[⟨Rates.key l,Rates.order l,((Rates.order l).factorial:ℂ)⁻¹⟩],fun z => ?_⟩
      rw [compensated hf,zero_mul,compensate_zero _ hn]
      simp only [totalAtoms,List.map_singleton,List.sum_singleton,Atom.read]
      ring
    let p := pivot hf
    obtain ⟨u,hu⟩ := ih _ (p.short p.low)
    obtain ⟨v,hv⟩ := ih _ (p.short p.high)
    have hi : p.den 0 ≠ 0 := by simpa [Pivot.den,value,sub_ne_zero] using p.lt.ne'
    let d := (p.den 0)⁻¹
    refine ⟨multiply d u ++ multiply (-d) v,fun z => ?_⟩
    rw [p.identity hi,Pivot.cut,hu,hv,total_append,total_mul,total_mul]
    unfold d
    ring
theorem fractions (l : List Charge) : ∃ s, ∀ H : ℂ, H ≠ 0 →
    compensate l H = totalAtoms s H / H^Rates.order l := by
  let r := l.map (fun u => (u.2,(0:ℝ)))
  obtain ⟨s,hs⟩ := polynomial r
  refine ⟨s,fun H hH => ?_⟩
  have he := dilation (c := 0) (d := H) (u := H) Prod.swap r (by
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    simp [value]) 1
  have hr : r.map Prod.swap = l.map pure := by simp [r,List.map_map,Function.comp_def,pure]
  rw [hr,mul_one,hs,show Rates.order r=Rates.order l by simp [Rates.order,r]] at he
  exact (eq_div_iff (pow_ne_zero _ hH)).mpr ((mul_comm _ _).trans he.symm)
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Fractions
section -- module Hilbert16.Transfer.Clusters.Profiles
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Letters
variable (L : Letters I) (Q : Set I)
public abbrev Active (Q : Set I) := {w : List I // ∃ j ∈ w, j ∈ Q}
public def lift : Letters (Active Q) where
  damp := L.damp
  left w := (w.val.map L.left).sum
  right w := (w.val.map L.right).sum
  degree w := (w.val.map L.degree).sum
lemma Generators.raise {S : AddSubmonoid Charge} (h : L.Generators S) : (L.lift Q).Generators S := by
  have ht (f : I → Charge) (hf : ∀ i, f i ∈ S) (w : List I) : (w.map f).sum ∈ S := by
    induction w with
    | nil => exact S.zero_mem
    | cons i w ih => exact S.add_mem (hf i) ih
  exact ⟨h.damp,fun w => ht _ h.left w.val,fun w => ht _ h.right w.val⟩
public structure Fast (H : Charge →+ ℝ) (A : ℝ) : Prop where
  damp : 0 ≤ H L.damp
  left : ∀ i, 0 ≤ H (L.left i)
  right : ∀ i, 0 ≤ H (L.right i)
  fast : ∀ i ∈ Q, 2*A ≤ H (L.left i) + H (L.right i)
lemma Fast.raise {H : Charge →+ ℝ} {A : ℝ} (h : L.Fast Q H A) : (L.lift Q).Positive H A := by
  have hg (f : I → Charge) (hf : ∀ i, 0 ≤ H (f i)) (w : List I) :
      0 ≤ H (w.map f).sum ∧ ∀ i ∈ w, H (f i) ≤ H (w.map f).sum := by
    induction w with
    | nil => simp
    | cons j w ih =>
      simp only [List.map_cons,List.sum_cons,map_add]
      refine ⟨add_nonneg (hf j) ih.1,fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl|hi
      · exact le_add_of_nonneg_right ih.1
      exact (ih.2 i hi).trans (le_add_of_nonneg_left (hf j))
  refine ⟨h.damp,fun w => (hg _ h.left w.val).1,fun w => (hg _ h.right w.val).1,fun w => ?_⟩
  obtain ⟨i,hi,hf⟩ := w.property
  exact (h.fast i hf).trans (add_le_add ((hg _ h.left w.val).2 i hi) ((hg _ h.right w.val).2 i hi))
public def profiles (g : I → ℂ) (c z t u : ℂ) (i : I) := (Mode.mk g c z : Mode L).letter i t * u^L.degree i
lemma product (g : I → ℂ) (c z t u) (w : List I) :
    (w.map (L.profiles g c z t u)).prod = (w.map g).prod *
      Complex.exp (-value (w.map L.left).sum c*t) * Complex.exp (-value (w.map L.right).sum c*(z-t)) *
      u^(w.map L.degree).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,ih,value_add,neg_add_rev,add_mul,Complex.exp_add,pow_add]
    unfold profiles Mode.letter
    ring
open scoped Classical in
public def erase (Q : Set I) (g : I → ℂ) (i : I) := if i ∈ Q then 0 else g i
lemma erase_zero (g : I → ℂ) (w : Active Q) : (w.val.map (erase Q g)).prod = 0 := by
  obtain ⟨i,hi,hg⟩ := w.2
  exact List.prod_eq_zero (List.mem_map.mpr ⟨i,hi,by simp [erase,hg]⟩)
lemma erase_eq (g : I → ℂ) {w : List I} (h : ¬∃ j ∈ w, j ∈ Q) : w.map (erase Q g) = w.map g :=
  List.map_congr_left fun i hi => if_neg (fun he => h ⟨i,hi,he⟩)
theorem active_sum {g : I → ℂ} {v : List I → ℂ} {a b : ℂ}
    (h : HasSum (fun w => v w*(w.map g).prod) a)
    (he : HasSum (fun w => v w*(w.map (erase Q g)).prod) b) :
    HasSum (fun w : Active Q => v w.val*(w.val.map g).prod) (a-b) := by
  let d := fun w => v w*(w.map g).prod - v w*(w.map (erase Q g)).prod
  have hs : HasSum d (a-b) := h.sub he
  let e : Active Q → List I := Subtype.val
  have hi : Function.Injective e := Subtype.val_injective
  have hv : Function.support d ⊆ range e := by
    intro w hw
    by_cases ha : ∃ j ∈ w, j ∈ Q
    · exact ⟨⟨w,ha⟩,rfl⟩
    exact (hw (by simp [d,erase_eq Q g ha])).elim
  have ht := (hi.tsum_eq hv).trans hs.tsum_eq
  have hj : HasSum (d ∘ e) (a-b) := ht ▸ (hs.summable.comp_injective hi).hasSum
  simpa only [Function.comp_def,d,e,erase_zero,mul_zero,sub_zero] using hj
end Letters
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Profiles
section -- module Hilbert16.Transfer.Clusters.Taylor
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
open Metric Letters
open Flags.Generated (WordExpansion)
lemma factors (g : I → ℂ) (L : Letters I) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖g i‖*Real.exp (2*L.degree i) ≤ r) (w : List I) :
    ‖(w.map g).prod‖*Real.exp (2*(w.map L.degree).sum) ≤ r^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,norm_mul,
      Nat.cast_add,mul_add,Real.exp_add,pow_succ',mul_mul_mul_comm]
    exact mul_le_mul (h i) ih (by positivity) hr
lemma factors_active (g : I → ℂ) (L : Letters I) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    {Q : Set I} (h : ∀ i, ‖g i‖*Real.exp (2*L.degree i) ≤ r)
    (he : ∀ i ∈ Q, ‖g i‖*Real.exp (2*L.degree i) ≤ d*r) (w : Active Q) :
    ‖(w.val.map g).prod‖*Real.exp (2*(w.val.map L.degree).sum) ≤ d*r^w.val.length := by
  classical
  obtain ⟨i,hi,hf⟩ := w.2
  have hv := List.perm_cons_erase hi
  rw [(hv.map g).prod_eq,(hv.map L.degree).sum_eq,hv.length_eq,
    List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,norm_mul,
    Nat.cast_add,mul_add,Real.exp_add,pow_succ',mul_mul_mul_comm,← mul_assoc d]
  exact mul_le_mul (he i hf) (factors g L hr h _) (by positivity) (by positivity)
variable [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ}
  {a : Y → I → ℂ} {b : Y → ℂ}
public structure Input (L : Letters I) (Q : Set I) (p : Y) (f : Y × (I → ℂ) → ℂ) where
  T : WordExpansion p f
  A : ℝ
  M : ℝ
  D : ℂ
  pos : 0 < A
  large : margin A ≤ M
  g : Y → I → ℂ
  u : Y → ℂ
  hu : AnalyticAt ℂ u p
  u₀ : ‖u p‖ < 1
  hg : ∀ i, AnalyticAt ℂ (fun y => g y i) p
  g₀ : ∀ i, ‖g p i‖*Real.exp (2*L.degree i) < T.span
  fast : ∀ i ∈ Q, g p i = 0
namespace Input
variable (H : Input L Q p f) {y : Y}
public def cost := ‖H.D‖*H.M
public def rate := (1+H.cost*∑' w : Active Q, H.T.bound w.val)⁻¹
public def terms (y : Y) (w : Active Q) := H.D * H.T.coeff w.val y * (w.val.map (H.g y)).prod
lemma mpos : 0 < H.M := (margin_pos H.A).trans_le H.large
lemma nonneg : 0 ≤ H.cost := mul_nonneg (norm_nonneg _) H.mpos.le
lemma positive (w : List I) : 0 ≤ H.T.bound w := (mul_nonneg (norm_nonneg _) (pow_nonneg H.T.span_pos.le _)).trans
  (H.T.majorant p (mem_ball_self H.T.radius_pos) w)
lemma spos : 0 ≤ ∑' w : Active Q, H.T.bound w.val := tsum_nonneg fun _ => H.positive _
lemma rpos : 0 < H.rate := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg H.nonneg H.spos))
public def budget : (L.lift Q).Budget H.A H.M where
  pos := H.pos
  large := H.large
  weight w := H.rate*H.cost*H.T.bound w.val
  nonneg w := mul_nonneg (mul_nonneg H.rpos.le H.nonneg) (H.positive _)
  sum := (H.T.summable.comp_injective Subtype.val_injective).mul_left _
  small := by
    rw [tsum_mul_left,mul_assoc,rate,← div_eq_inv_mul,div_lt_one
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg H.nonneg H.spos))]
    linarith
public structure Good (y : Y) : Prop where
  mem : y ∈ ball p H.T.radius
  hu : AnalyticAt ℂ H.u y
  small : ‖H.u y‖ ≤ 1
  hg : ∀ i, AnalyticAt ℂ (fun y => H.g y i) y
  amp : ∀ i, ‖H.g y i‖*Real.exp (2*L.degree i) ≤ H.T.span
  fast : ∀ i ∈ Q, ‖H.g y i‖*Real.exp (2*L.degree i) ≤ H.rate*H.T.span
theorem eventually_good : ∀ᶠ y in 𝓝 p, H.Good y := by
  have hi (i) := (H.hg i).continuousAt.norm.mul_const (Real.exp (2*L.degree i))
  have h₁ := eventually_all.mpr fun i => (hi i).eventually_lt continuousAt_const (H.g₀ i)
  have h₂ : ∀ᶠ y in 𝓝 p, ∀ i ∈ Q, ‖H.g y i‖*Real.exp (2*L.degree i) < H.rate*H.T.span := by
    refine (Set.toFinite Q).eventually_all.mpr fun i h => (hi i).eventually_lt continuousAt_const ?_
    rw [H.fast i h,norm_zero,zero_mul]
    exact mul_pos H.rpos H.T.span_pos
  filter_upwards [ball_mem_nhds _ H.T.radius_pos,H.hu.eventually_analyticAt,
    H.hu.continuousAt.norm.eventually_lt continuousAt_const H.u₀,
    eventually_all.mpr (fun i => (H.hg i).eventually_analyticAt),h₁,h₂] with y hy hu hb hg ha he
  exact ⟨hy,hu,hb.le,hg,fun i => (ha i).le,fun i h => (he i h).le⟩
public def domain := interior {y | H.Good y}
lemma mem_domain : p ∈ H.domain := mem_interior_iff_mem_nhds.mpr H.eventually_good
end Input
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Taylor
section -- module Hilbert16.Transfer.Clusters.Scalar
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
open Metric Letters
variable [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ}
namespace Input
variable (H : Input L Q p f) {y : Y}
lemma fit (hy : H.Good y) : H.budget.Fits (H.terms y) := by
  intro w
  have ht := H.T.majorant y hy.mem w.val
  have hv := factors_active (H.g y) L H.T.span_pos.le H.rpos.le hy.amp hy.fast w
  have hp := H.mpos
  have hr := H.rpos
  rw [terms,norm_mul,norm_mul]
  calc
    _ = (‖H.D‖*H.M*‖H.T.coeff w.val y‖) * (‖(w.val.map (H.g y)).prod‖*Real.exp (2*(w.val.map L.degree).sum)) := by
      unfold Letters.lift; ring
    _ ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖)*(H.rate*H.T.span^w.val.length) := by gcongr
    _ = (H.rate*‖H.D‖*H.M)*(‖H.T.coeff w.val y‖*H.T.span^w.val.length) := by ring
    _ ≤ (H.rate*‖H.D‖*H.M)*H.T.bound w.val := by gcongr
    _ = _ := by unfold budget cost; ring
lemma analytic (hy : H.Good y) (w : Active Q) : AnalyticAt ℂ (fun y => H.terms y w) y := by
  have hi (s : List I) : AnalyticAt ℂ (fun y => (s.map (H.g y)).prod) y := by
    induction s with
    | nil => exact analyticAt_const
    | cons i w ih => exact (hy.hg i).mul ih
  exact (analyticAt_const.mul (H.T.analytic w _ hy.mem)).mul (hi _)
public def family : Family (L.lift Q) H.domain where
  A := H.A
  M := H.M
  B := H.budget
  g := H.terms
  u := H.u
  openJ := isOpen_interior
  hg := fun w _ hy => H.analytic (interior_subset hy) w
  hu := fun _ hy => (interior_subset hy).hu
  fits := fun _ hy => H.fit (interior_subset hy)
  small := fun _ hy => (interior_subset hy).small
lemma admits {R : Rates H.A} (h : L.Generators R.S) (hp : L.Fast Q (height 0) (2*H.A)) :
    H.family.Admits R := ⟨h.raise _ _,hp.raise _ _⟩
public def state (x : (ℂ × ℂ) × Y) (t u : ℂ) := L.profiles (H.g x.2) x.1.1 x.1.2 t u
theorem field {t u : ℂ} (hy : H.Good y) (hv : ‖H.state ((c,z),y) t u‖ ≤ H.T.span) :
    (H.family.mode ((c,z),y)).field t u = H.D * (f (y,H.state ((c,z),y) t u) - f (y,erase Q (H.state ((c,z),y) t u))) := by
  let v := H.state ((c,z),y) t u
  have he : ‖erase Q v‖ ≤ H.T.span := by
    rw [pi_norm_le_iff_of_nonneg H.T.span_pos.le]
    intro i
    unfold erase
    split_ifs
    · simpa using H.T.span_pos.le
    exact (norm_le_pi_norm v i).trans hv
  have ht := (active_sum Q (H.T.sums _ hy.mem _ hv) (H.T.sums _ hy.mem _ he)).mul_left H.D
  refine (tsum_congr (fun w : Active Q => ?_)).trans ht.tsum_eq
  change H.terms y w * Complex.exp (-value (w.val.map L.left).sum c*t) *
    Complex.exp (-value (w.val.map L.right).sum c*(z-t)) * u^(w.val.map L.degree).sum =
      H.D * (H.T.coeff w.val y * (w.val.map (L.profiles (H.g y) c z t u)).prod)
  rw [product,terms]
  ring
lemma real_bound (hy : H.Good y) {c z t : ℝ} (hp : L.Fast Q (height c) H.A)
    (ht : t ∈ Icc 0 z) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖H.state ((c,z),y) t u‖ ≤ H.T.span := by
  have ha {a : Charge} {s : ℝ} (hs : 0 ≤ s) (he : 0 ≤ height c a) :
      ‖Complex.exp (-value a c*s)‖ ≤ 1 := by
    rw [exp_total,Real.exp_le_one_iff,neg_nonpos]
    exact (mul_nonneg hs (norm_nonneg _)).trans (real_sector _ _ hs he)
  rw [pi_norm_le_iff_of_nonneg H.T.span_pos.le]
  intro i
  simp only [state,profiles,Mode.letter,norm_mul,norm_pow,← Complex.ofReal_sub]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hu)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (ha (sub_nonneg.mpr ht.2) (hp.right _))).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (ha ht.1 (hp.left _))).trans ?_
  exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))).trans (hy.amp i)
theorem normalized {c z : ℝ} (hy : H.Good y) (hp : L.Fast Q (height c) H.A) (hz : 0 < z)
    {v : ℝ → ℂ} (h₀ : v 0 = H.u y) (hb : ∀ t : Time, ‖v t‖ ≤ 1)
    (hd : ∀ t : Time, let X := H.state ((c,z),y) (z*(t:ℝ)) (v t)
      HasDerivAt v (z*(H.D*(f (y,X)-f (y,erase Q X))-value L.damp c*v t)) (t:ℝ)) :
    H.family.endpt ((c,z),y) = v 1 := by
  unfold Family.endpt
  change (H.family.mode ((c,z),y)).endpt (H.u y) = _
  rw [← h₀]
  refine Mode.normalized _ (H.fit hy) (hp.raise _ _) rfl rfl hz hb (fun t => ?_)
  have ht := H.real_bound hy hp (show z*(t:ℝ) ∈ Icc 0 z from
    ⟨mul_nonneg hz.le t.2.1,mul_le_of_le_one_right hz.le t.2.2⟩) (hb t)
  rw [Complex.ofReal_mul] at ht
  rw [H.field hy ht]
  exact hd t
end Input
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Scalar
section -- module Hilbert16.Transfer.Clusters.Lattice
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
public def pulses (S : Set Charge) : AddSubmonoid Charge where
  carrier := {a | ∃ w : List Charge, (∀ i ∈ w, i ∈ S) ∧ w.sum = a}
  zero_mem' := ⟨[],by simp,rfl⟩
  add_mem' := by
    rintro _ _ ⟨w,hw,rfl⟩ ⟨u,hu,rfl⟩
    exact ⟨w++u,fun i hi => (List.mem_append.mp hi).elim (hw _) (hu _),List.sum_append⟩
lemma pulses_mem {S : Set Charge} (ha : a ∈ S) : a ∈ pulses S :=
  ⟨[a],by simpa using ha,List.sum_singleton⟩
lemma list_bound {K : ℝ} (w : List Charge)
    (h : ∀ i ∈ w, 1 ≤ K*i.1 ∧ |i.2| ≤ K*i.1) :
    (w.length:ℝ) ≤ K*w.sum.1 ∧ |w.sum.2| ≤ K*w.sum.1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨h₁,h₂⟩ := h _ List.mem_cons_self
    obtain ⟨h₃,h₄⟩ := ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons,List.sum_cons,Prod.fst_add,Prod.snd_add,Nat.cast_succ,mul_add]
    exact ⟨by linarith, (abs_add_le _ _).trans (add_le_add h₂ h₄)⟩
lemma exists_rates {A : ℝ} (hA : 0 < A) {S : Set Charge} (hS : S.Finite)
    (hp : ∀ a ∈ S, a ≠ 0 → 0 < a.1) :
    ∃ R : Rates A, ∀ a ∈ S, a ∈ R.S := by
  let V := S \ {0}
  have hV : V.Finite := hS.subset sdiff_subset
  obtain ⟨K,hK⟩ := ((hV.image (fun a => (1+|a.2|)/a.1)).insert 1).bddAbove
  have h₀ := hK (mem_insert _ _)
  have hb {a} (ha : a ∈ V) : 1 ≤ K*a.1 ∧ |a.2| ≤ K*a.1 := by
    have ht := hp a ha.1 ha.2
    have he := (div_le_iff₀ ht).mp (hK (mem_insert_of_mem _ (mem_image_of_mem _ ha)))
    constructor <;> linarith [abs_nonneg a.2]
  refine ⟨⟨pulses V,K,hA,h₀,?_,?_⟩,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (list_bound w fun i hi => hb (hw _ hi)).2
  · intro H
    obtain ⟨n,hn⟩ := exists_nat_gt (K*H)
    refine ((finite_words hV n).image (fun w => w.sum)).subset ?_
    rintro _ ⟨⟨w,hw,rfl⟩,hh⟩
    have hv := (list_bound w fun i hi => hb (hw _ hi)).1
    have he := hv.trans ((mul_le_mul_of_nonneg_left hh (by linarith)).trans hn.le)
    exact ⟨w,⟨Nat.cast_le.mp he,hw⟩,rfl⟩
  intro a ha
  by_cases h : a = 0
  · subst a; exact (pulses V).zero_mem
  exact pulses_mem ⟨ha,h⟩
theorem Letters.rates [Finite I] (L : Letters I) {A : ℝ} (hA : 0 < A)
    (h₀ : L.damp ≠ 0 → 0 < L.damp.1)
    (h₁ : ∀ i, L.left i ≠ 0 → 0 < (L.left i).1)
    (h₂ : ∀ i, L.right i ≠ 0 → 0 < (L.right i).1) :
    ∃ R : Rates A, L.Generators R.S := by
  have hS := ((finite_range L.left).union (finite_range L.right)).insert L.damp
  obtain ⟨R,hR⟩ := exists_rates hA hS (by
    rintro _ (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact h₀
    · exact h₁ i
    exact h₂ i)
  exact ⟨R,hR _ (Or.inl rfl),fun i => hR _ (Or.inr (Or.inl ⟨i,rfl⟩)),
    fun i => hR _ (Or.inr (Or.inr ⟨i,rfl⟩))⟩
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Clusters.Lattice
section -- module Hilbert16.Transfer.Comparable.Spectrum
noncomputable section
namespace Hilbert16.Transfer.Cluster
open Set Filter Topology ODE
variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type}
namespace Rates
open scoped Classical
variable {A ρ : ℝ} (R : Rates A)
public def Keys := {v : ℝ // ∃ a ∈ R.S, a.1 = v}
public def origin : R.Keys := ⟨0,0,R.S.zero_mem,rfl⟩
lemma key_pos (v : R.Keys) : 0 ≤ v.val := by
  obtain ⟨a,ha,ht⟩ := v.2
  exact (R.nonneg ha).trans_eq ht
public def spectrum (hρ : 0 < ρ) : Transfer.Index R.Keys where
  rate v := v.val*ρ
  injective _ _ he := Subtype.ext (mul_right_cancel₀ hρ.ne' he)
  finite d := by
    have h := ((R.finite (d/ρ)).image Prod.fst).preimage (f := fun v : R.Keys => v.val) Subtype.val_injective.injOn
    refine h.subset fun v hv => ?_
    obtain ⟨a,ha,he⟩ := v.2
    exact ⟨a,⟨ha,he.le.trans ((le_div_iff₀ hρ).mpr hv)⟩,he⟩
public def fiber (v : R.Keys) := (R.cut v.val).filter (fun k => key k = v.val)
@[simp] lemma mem_fiber (v : R.Keys) : k ∈ R.fiber v ↔ R.Legal k ∧ Flat k ∧ key k = v.val := by
  simp only [fiber,Finset.mem_filter,mem_cut]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
  exact fun h => ⟨⟨h.1,h.2.1,h.2.2.le⟩,h.2.2⟩
lemma grouped (hρ : 0 < ρ) (H : ℝ) (g : List Charge → ℂ) :
    ∑ k ∈ R.cut H, g k = ∑ v ∈ (R.spectrum hρ).cut (H*ρ), ∑ k ∈ R.fiber v, g k := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext k
    simp only [mem_cut,Finset.mem_biUnion,Index.mem_cut,mem_fiber]
    constructor
    · rintro ⟨hk,hf,hv⟩
      obtain ⟨a,ha,he⟩ := hk.key
      exact ⟨⟨key k,a,hk.mem a ha,he⟩,mul_le_mul_of_nonneg_right hv hρ.le,hk,hf,rfl⟩
    rintro ⟨v,hv,hk,hf,he⟩
    exact ⟨hk,hf,he.le.trans (le_of_mul_le_mul_right hv hρ)⟩
  intro v _ w _ he
  exact Finset.disjoint_left.mpr fun k hv hw =>
    he (Subtype.ext (((R.mem_fiber _).mp hv).2.2.symm.trans ((R.mem_fiber _).mp hw).2.2))
lemma legal_zero : R.Legal [0] := by
  refine ⟨by simp,fun a k hk => ?_,by simp⟩
  have hs := hk.length_le
  have he : k=[] := by simpa using hs
  have ha := hk.subset List.mem_cons_self
  simp_all
lemma zero_only (hk : R.Legal k) (hf : Flat k) (he : key k=0) : k=[0] := by
  have ht := hk.bound hf
  rw [he] at ht
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil hk.nonempty
  change 2*A*(l.length:ℝ) ≤ 0 at ht
  have hv : (l.length:ℝ)=0 := by nlinarith [R.pos,Nat.cast_nonneg (α := ℝ) l.length]
  have hl : l=[] := by simpa using hv
  have hi := R.curve _ (hk.mem _ List.mem_cons_self)
  change a.1=0 at he
  rw [he,mul_zero,abs_nonpos_iff] at hi
  rw [hl,show a = 0 from Prod.ext he hi]
@[simp] lemma fiber_origin : R.fiber R.origin = {[0]} := by
  ext k
  simp only [mem_fiber,Finset.mem_singleton]
  exact ⟨fun h => R.zero_only h.1 h.2.1 h.2.2,by rintro rfl; exact ⟨R.legal_zero,by simp [Flat],rfl⟩⟩
end Rates
end Hilbert16.Transfer.Cluster
end
end -- module Hilbert16.Transfer.Comparable.Spectrum
section -- module Hilbert16.Transfer.Comparable.Model
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
public structure Comparable {r : Fin (n+1)} (V : L.View bg J r) {I : Type} {M : Cluster.Letters I}
    (F : Cluster.Family M J) where
  D : V.Clock
  E : V.Clock
  ρ : ℝ
  rate : 0 < ρ
  R : Cluster.Rates F.A
  admits : F.Admits R
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
public def Q := P.D.high r P.ρ
public def Δ := P.E.low r
public def slope (x : Point n Y) := P.Δ x / P.Q x
public def coords (x : Point n Y) := ((P.slope x,P.Q x),x.2)
public def value := F.endpt ∘ P.coords
public def valid := {x : Point n Y | V.Good x ∧ (P.Δ = (fun x => P.E.a x.2) ∨ P.Δ x ≠ 0)}
public def base (_P : Comparable V F) (y : Y) := F.coefficient [0] (0,y)
public def coefficient (k : List Cluster.Charge) (x : Point n Y) := F.coefficient k (P.slope x,x.2)
public def Safe (A : ℝ) := 0 < A ∧ P.D.mass/A < P.ρ/2 ∧ P.E.mass/A < P.ρ/(8*P.R.K) ∧
  ∀ j, Buffers A (extend (prev r).isLt (V.move j))
lemma safe : ∀ᶠ A in atTop, P.Safe A := by
  have h := eventually_all.mpr (fun j => eventually_buffers (extend (prev r).isLt (V.move j)))
  have h₁ := P.rate
  have h₂ := P.R.kpos
  filter_upwards [eventually_gt_atTop (0:ℝ),h,
    eventually_gt_atTop (P.D.mass/(P.ρ/2)),eventually_gt_atTop (P.E.mass/(P.ρ/(8*P.R.K)))] with A hA h hd he
  rw [div_lt_iff₀ (half_pos h₁)] at hd
  rw [div_lt_iff₀ (by positivity)] at he
  exact ⟨hA,(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),h⟩
lemma coeff_hol {k : List Cluster.Charge} (hk : P.R.Legal k) (hf : Cluster.Flat k) {y : Y} (hy : y ∈ J) :
    AnalyticAt ℂ (F.coefficient k) (0,y) := by
  let G := (P.R.guard (Cluster.Rates.key k)).some
  exact P.admits.analytic G ((P.R.mem_cut _ _).mpr ⟨hk,hf,le_rfl⟩) _ ⟨Metric.mem_ball_self G.pos,hy⟩
lemma base_hol : AnalyticOnNhd ℂ P.base J := fun _ hy =>
  (P.coeff_hol P.R.legal_zero (by simp [Cluster.Flat]) hy).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
variable (h : T.Inputs bg J K ord)
include h
lemma point_valid : ∀ᶠ x in T.points 0 (T.zone r), T.point ord x ∈ P.valid :=
  (V.good h).and (P.E.eventually_ne h)
lemma slope_zero : Tendsto (T.eval ord P.slope) (T.points 0 (T.zone r)) (𝓝 0) :=
  P.D.slope_tends P.E h P.rate.ne'
variable (hs : P.Safe A)
include hs
lemma lower : ∀ᶠ x in T.points 0 (T.zone r), P.ρ/2*T.re r x ≤ (T.eval ord P.Q x).re :=
  P.D.high_lower h hs.1 hs.2.1
lemma diverges : Tendsto (fun x => (T.eval ord P.Q x).re) (T.points 0 (T.zone r)) atTop :=
  tendsto_atTop_mono' _ (P.lower h hs) ((T.re_large r 0).const_mul_atTop (half_pos P.rate))
theorem region : ∀ᶠ x in T.points 0 (T.zone r), P.R.Zone (T.eval ord P.slope x) (T.eval ord P.Q x) := by
  have hp := P.R.pos
  have hk := P.R.kpos
  have hf := (P.D.high_domain h hs.1 (hs.2.1.trans (half_lt_self P.rate))).cone
  have ha := ((P.slope_zero h).norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/4)
  filter_upwards [P.lower h hs,(P.diverges h hs).eventually_gt_atTop 0,ha,P.E.low_real h hs.1 hs.2.2.1,
    hf.eventually_gt_atTop (16/F.A)] with x hv hn ha hd hg
  let z := T.eval ord P.Q x
  let c := T.eval ord P.slope x
  have hq : z ≠ 0 := fun he => by change 0 < z.re at hn; simp [he] at hn
  change 16/F.A < z.re/Real.log (2+‖z‖) at hg
  change P.R.Zone c z
  refine ⟨hn,ha,?_,?_⟩
  · rw [show c*z=T.eval ord P.Δ x from div_mul_cancel₀ _ hq]
    change |(T.eval ord P.Δ x).re| < _ at hd
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hd
    change _ ≤ z.re at hv
    linarith
  have hl := Real.log_pos (show 1 < 2+‖z‖ by linarith [norm_nonneg z])
  rw [div_lt_div_iff₀ hp hl] at hg
  have ht := Real.exp_lt_exp.mpr (show Real.log (2+‖z‖) < z.re*F.A/16 by linarith)
  rw [Real.exp_log (by positivity)] at ht
  linarith
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Model
section -- module Hilbert16.Transfer.Comparable.Row
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster
public def term (k : List Charge) (x : Point n Y) :=
  P.coefficient k x * Complex.exp (-(Rates.key k:ℂ)*P.D.low r x) * P.Q x^Rates.order k * compensate k (P.Δ x)
public def row (v : P.R.Keys) (x : Point n Y) := ∑ k ∈ P.R.fiber v, P.term k x
lemma peel {k : List Charge} (hk : Flat k) (x : Point n Y) (hx : P.Q x ≠ 0) :
    P.coefficient k x * kernel k (P.slope x,P.Q x) =
      Complex.exp (-((Rates.key k*P.ρ:ℝ):ℂ)*x.1 r) * P.term k x := by
  rw [_root_.Hilbert16.Transfer.Cluster.compensated hk,slope,div_mul_cancel₀ _ hx]
  have he : Complex.exp (-(Rates.key k:ℂ)*P.Q x) =
      Complex.exp (-((Rates.key k*P.ρ:ℝ):ℂ)*x.1 r)*Complex.exp (-(Rates.key k:ℂ)*P.D.low r x) := by
    rw [← Complex.exp_add,Complex.ofReal_mul,Q,View.Clock.high]
    congr 1
    ring
  rw [he,term]
  ring
lemma rows (H : ℝ) (x : Point n Y) (hx : P.Q x ≠ 0) :
    F.truncate P.R H (P.coords x) = ∑ v ∈ (P.R.spectrum P.rate).cut (H*P.ρ),
      Complex.exp (-((v.val*P.ρ:ℝ):ℂ)*x.1 r) * P.row v x := by
  rw [Family.truncate,P.R.grouped P.rate]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [row,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨_,hf,he⟩ := (P.R.mem_fiber v).mp hk
  rw [← he]
  exact P.peel hf x hx
@[simp] lemma origin_row : P.row P.R.origin = P.coefficient [0] := by
  funext x
  simp [row,term,Rates.key,Rates.order,compensate,Cluster.pure,Cluster.value]
variable [l.NeBot]
lemma coefficient_plain {k : List Charge} (hk : P.R.Legal k) (hf : Flat k) :
    V.book.Plain J P.valid (P.coefficient k) (fun y => F.coefficient k (0,y)) :=
  (P.D.slope (fun _ hx => hx.1) P.E P.rate.ne').comp fun _ hy => P.coeff_hol hk hf hy
lemma origin_plain : V.book.Plain J P.valid (P.row P.R.origin) P.base := by
  rw [P.origin_row]
  exact P.coefficient_plain P.R.legal_zero (by simp [Flat])
lemma compensated_read (k : List Charge) : V.book.Reads J P.valid (fun x => compensate k (P.Δ x)) := by
  by_cases h₀ : P.Δ = fun x => P.E.a x.2
  · rw [h₀]
    exact Catalogue.Reads.plain (.ord (a := fun y => compensate k (P.E.a y))
      (fun y hy => (compensate_hol _ _).comp (P.E.analytic _ hy)))
  obtain ⟨s,hs,hc,he⟩ := P.E.split.resolve_left h₀
  change P.Δ = _ at he
  have ht : ∀ x ∈ P.valid, V.Good x := fun _ hx => hx.1
  have hd := P.E.dep _ hs hc
  have hu : V.book.Reads J P.valid P.Δ := he.symm ▸ P.E.read ht hd hs.le
  have hi : V.book.Reads J P.valid (fun x => (P.Δ x)⁻¹) := by
    rw [he]
    exact Catalogue.Reads.plain (P.E.reciprocal ht hd hs.le hc)
  have ha (w : List Atom) : V.book.Reads J P.valid (fun x => totalAtoms w (P.Δ x)) := by
    induction w with
    | nil => exact Catalogue.Reads.const 0
    | cons a w ih =>
      exact (((Catalogue.Reads.const a.coeff).mul (hu.pow a.degree)).mul (P.E.exponential a.exponent)).add ih
  obtain ⟨w,hw⟩ := fractions k
  refine ((ha w).mul (hi.pow (Rates.order k))).congr fun x hx => ?_
  rw [hw _ (hx.2.resolve_left h₀),div_eq_mul_inv,inv_pow]
theorem row_read (v : P.R.Keys) : V.book.Reads J P.valid (P.row v) := by
  refine Catalogue.Reads.sum fun k hk => ?_
  obtain ⟨hl,hf,he⟩ := (P.R.mem_fiber v).mp hk
  have ho := Catalogue.Reads.plain (P.coefficient_plain hl hf)
  have ht : V.book.Reads J P.valid P.Q := P.D.read (fun _ hx => hx.1) V.dep le_rfl
  exact ((ho.mul (P.D.exponential (Rates.key k))).mul (ht.pow (Rates.order k))).mul (P.compensated_read k)
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Row
section -- module Hilbert16.Transfer.Comparable.Holo
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
lemma Q_ne {x : Point n Y} (hh : P.R.Zone (P.slope x) (P.Q x)) : P.Q x ≠ 0 := by
  intro he
  have hv := hh.1
  simp [he] at hv
lemma hol {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : X → Point n Y} {x : X} (hy : (u x).2 ∈ J) (hh : P.R.Zone (P.slope (u x)) (P.Q (u x)))
    (hz : ∀ j ≤ r, AnalyticAt ℂ (fun x => (u x).1 j) x) (ho : AnalyticAt ℂ (fun x => (u x).2) x) :
    AnalyticAt ℂ (fun x => P.value (u x)) x := by
  have hl (D : V.Clock) : AnalyticAt ℂ (fun x => D.low r (u x)) x :=
    (Finset.analyticAt_fun_sum _ (fun j hj =>
      analyticAt_const.mul (hz _ (Finset.mem_Iio.mp hj).le))).add ((D.analytic _ hy).comp_of_eq ho rfl)
  have hq : AnalyticAt ℂ (fun x => P.Q (u x)) x := (analyticAt_const.mul (hz r le_rfl)).add (hl P.D)
  exact (P.admits.endpoint hh hy).1.comp_of_eq ((((hl P.E).div hq (P.Q_ne hh)).prod hq).prod ho) rfl
variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs
lemma analytic : ∀ᶠ x in T.points 0 (T.zone r), AnalyticAt ℂ P.value (T.point ord x) := by
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.region h hs] with x hx hv
  exact P.hol (u := id) (h.subset hx) hv (fun j _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) j).analyticAt _).comp analyticAt_fst)
    analyticAt_snd
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot] h hs in
private lemma paths : ∀ᶠ x in T.points 0 (T.zone r), ∀ j ≤ r,
    AnalyticAt ℂ (Moving.sectionAt x.1 (T.Z j)) x.2 :=
  eventually_all.mpr fun _j => eventually_all.mpr fun hj => (T.Z_hol hj 0).filter_mono (T.sectors 0 r)
theorem regular (hr : r ≤ i) : T.Regular i 0 (T.zone i) (T.eval ord P.value) := by
  have ho := h.band.higher (Fin.zero_le r)
  have hh : ∀ᶠ x in T.points 0 (T.zone r),
      AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord P.value)) x.2 ∧
      ‖T.eval ord P.value x‖ ≤ ∑' w, F.B.weightOf w := by
    filter_upwards [ho.mem,ho.hol,P.region h hs,paths (T := T) (r := r)] with x hx hu hv hz
    exact ⟨P.hol (u := fun z => T.point ord (x.1,z)) (h.subset hx) hv hz hu,(P.admits.endpoint hv (h.subset hx)).2⟩
  have ht := hh.filter_mono (T.zone_le hr 0)
  exact .of_hol (ht.mono fun _ h => h.1) (.bounded (ht.mono fun _ h => h.2))
theorem joint [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hr : r ≤ i) : T.Joint ord i P.value := by
  refine Eventually.filter_mono (T.zone_le hr 0) ?_
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.region h hs,paths (T := T) (r := r)] with x hx hv hz
  have ha : AnalyticAt ℂ (T.loose P.value x.1) (x.2,ord x) := P.hol
    (u := fun y : ℂ × Y => (fun j => T.Z j (x.1,y.1), y.2))
    (h.subset hx) hv (fun j hj => (hz j hj).comp_of_eq analyticAt_fst rfl) analyticAt_snd
  exact ha.restrictScalars.contDiffAt
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Holo
section -- module Hilbert16.Transfer.Comparable.Near
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster
lemma gap : ∃ H > (0:ℝ), P.R.cut H = {[0]} := by
  have hv : ∀ᶠ H : ℝ in 𝓝[>] 0, ∀ k ∈ P.R.cut 1, Rates.key k ≠ 0 → H < Rates.key k := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    by_cases h : Rates.key k=0
    · exact .of_forall fun _ ht => (ht h).elim
    obtain ⟨hl,_,_⟩ := (P.R.mem_cut _ _).mp hk
    obtain ⟨a,ha,he⟩ := hl.key
    have hf := lt_of_le_of_ne ((P.R.nonneg (hl.mem _ ha)).trans_eq he) (Ne.symm h)
    exact ((eventually_lt_nhds hf).filter_mono nhdsWithin_le_nhds).mono fun _ hh _ => hh
  obtain ⟨H,h₀,h₁,hv⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (zero_lt_one: (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds).and hv)).exists
  refine ⟨H,h₀,Finset.ext fun k => ?_⟩
  rw [P.R.mem_cut,Finset.mem_singleton]
  constructor
  · rintro ⟨hk,hf,he⟩
    exact P.R.zero_only hk hf (by_contra fun hn => he.not_gt (hv _ ((P.R.mem_cut _ _).mpr ⟨hk,hf,he.trans h₁.le⟩) hn))
  rintro rfl
  exact ⟨P.R.legal_zero,by simp [Flat],h₀.le⟩
public def truncate (H : ℝ) := F.truncate P.R H ∘ P.coords
variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs
theorem estimate {H : ℝ} (hH : 0 ≤ H) :
    Expansion.Estimate (T.points 0 (T.zone r)) (T.re r)
      (T.eval ord P.value - T.eval ord (P.truncate H)) (H*P.ρ/8) := by
  let G := (P.R.guard H).some
  let C := G.constant*∑' w, F.B.weightOf w
  have ha := (P.slope_zero h).eventually (Metric.ball_mem_nhds _ G.pos)
  refine ⟨C,?_⟩
  filter_upwards [ha,(h.band.higher (Fin.zero_le r)).mem,P.region h hs,P.lower h hs] with x ha hy hz hl
  refine (P.admits.estimate G (mem_ball_zero_iff.mp ha) (h.subset hy) hz).trans ?_
  rw [sub_eq_add_neg,Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp C] : C ≤ Real.exp C)
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hl hH]))
    (Real.exp_pos _).le (Real.exp_pos _).le
theorem near {k : Filter (β × ℂ)} (hk : k ≤ T.points 0 (T.zone r)) {y : Y} (hy : y ∈ K)
    (ho : Tendsto ord k (𝓝 y)) : Tendsto (T.eval ord P.value) k (𝓝 (P.base y)) := by
  obtain ⟨H,hH,hv⟩ := P.gap
  have ht : P.truncate H = P.coefficient [0] := by
    funext x
    simp [truncate,Cluster.Family.truncate,hv,coords,coefficient,Cluster.value]
  have he := P.estimate h hs hH.le
  rw [ht] at he
  have hd : Expansion.Decays _ _ _ := ⟨_,by have := P.rate; positivity,he⟩
  have hf := (hd.tendsto (T.re_large r 0)).mono_left hk
  have ha := P.coeff_hol P.R.legal_zero (by simp [Flat]) (h.subset hy)
  have hc : Tendsto (T.eval ord (P.coefficient [0])) k (𝓝 (P.base y)) :=
    ha.continuousAt.tendsto.comp (((P.slope_zero h).mono_left hk).prodMk_nhds ho)
  simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hf.add hc
theorem extract {D : P.R.Keys → Tree n Y r.val}
    (hd : ∀ v x, x ∈ P.valid → P.row v x = (D v).root x)
    (d : ℝ) (ε : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) : ∃ s : Finset P.R.Keys,
    (P.R.spectrum P.rate).cut d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar r ε)) (T.re r) (T.eval ord P.value -
        ∑ v ∈ s, Expansion.weight (T.Z r) (-(P.R.spectrum P.rate).rate v) * T.eval ord (D v).root) d := by
  have hp := P.rate
  let H := 8*|d|/P.ρ
  have h₀ : 0 ≤ H := by unfold H; positivity
  have ht : H*P.ρ=8*|d| := div_mul_cancel₀ _ hp.ne'
  let S := P.R.spectrum P.rate
  refine ⟨S.cut (H*P.ρ),fun v hv => (S.mem_cut _ _).mpr (((S.mem_cut _ _).mp hv).trans ?_),?_⟩
  · rw [ht]; linarith [le_abs_self d,abs_nonneg d]
  have hle : d ≤ H*P.ρ/8 := by rw [ht]; linarith [le_abs_self d]
  obtain ⟨C,hC⟩ := (P.estimate h hs h₀).weaken ((T.re_large r 0).eventually_ge_atTop 0) hle
  refine ⟨C,Eventually.filter_mono (T.collar_zone _ _ he) ?_⟩
  filter_upwards [hC,P.point_valid h,P.region h hs] with x h' hx hz
  have ha : T.eval ord (P.truncate H) x = (∑ v ∈ S.cut (H*P.ρ),
      Expansion.weight (T.Z r) (-(P.R.spectrum P.rate).rate v) * T.eval ord (D v).root) x := by
    change F.truncate _ _ (P.coords (T.point ord x)) = _
    rw [P.rows H _ (P.Q_ne hz),Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hd _ _ hx]
    simp only [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg]
    rfl
  simpa only [Pi.sub_apply,ha] using h'
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Near
section -- module Hilbert16.Transfer.Comparable.Build
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {q : ℕ}
public structure Works (D : Tree n Y q) (hq : q ≤ n+1) : Prop where
  legal : D.Legal J
  fits : ∀ A, P.Safe A → L.FitsAll A bg J D hq
  joint : ∀ A, P.Safe A → L.JointAll A bg J D hq
public structure Centered (D : Tree n Y q) (hq : q ≤ n+1) : Prop where
  clean : D.Clean
  center : D.centerValue=P.base
  limit : ∀ A, P.Safe A → L.ConcentratesAll A bg J D hq
lemma works_read {C : Type} [Fintype C] (s : C → Exponent ((prev r).val+1))
    {H : C → Space Y V.Slots ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    P.Works (Tree.generated (prev r).isLt (V.book.gen s) H) (prev r).isLt := by
  refine ⟨Tree.generated_legal _ _ ha,?_,?_⟩
  · intro A h β m _ B U p T ord K hK
    exact T.fits_generated _ _ h.1 h.2.2.2 hK.band (fun _ hy => ha _ (hK.subset hy))
  intro A h β m _ B U p T ord K hK
  exact T.joint_generated _ _ h.1 h.2.2.2 hK.band (fun _ hy => ha _ (hK.subset hy))
public def Releases (v : P.R.Keys) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  (∀ x ∈ P.valid, P.row v x = D.root x) ∧ P.Works D hq ∧ (v = P.R.origin → P.Centered D hq)
theorem releases (v : P.R.Keys) : P.Releases v r.val r.isLt.le := by
  have ht : (prev r).val+1 = r.val := by
    have h : r.val ≠ 0 := fun he => V.nonzero (Fin.ext he)
    unfold prev; simp only; omega
  suffices P.Releases v ((prev r).val+1) (prev r).isLt by simpa only [ht] using this
  by_cases he : v = P.R.origin
  · subst v
    obtain ⟨H,ha,hc,hv⟩ := P.origin_plain
    let s := fun _ : Unit => (0:Exponent ((prev r).val+1))
    let h := (prev r).isLt
    let D := Tree.generated h (V.book.gen s) (fun _ => H)
    have he := center_generated (L := L) (bg := bg) h (V.book.gen s) () (fun _ => Subsingleton.elim _ _)
      rfl (F := fun _ => H) hc (fun _ hy _ => ha _ hy)
    refine ⟨D,?_,P.works_read s (fun _ hy _ => ha _ hy),fun _ =>
      ⟨he.1,he.2.1,fun A h => he.2.2 A h.1 h.2.2.2⟩⟩
    intro x hx
    change P.row _ x = ∑ _u : Unit, Catalogue.word (prev r) 0 x * H (V.book.args x)
    simpa using hv _ hx
  obtain ⟨C,_,s,H,ha,hv⟩ := P.row_read v
  exact ⟨Tree.generated (prev r).isLt (V.book.gen s) H,hv,P.works_read s ha,fun h => (he h).elim⟩
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Build
section -- module Hilbert16.Transfer.Comparable.Certified
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ}
public def Carries (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  D.root = P.value ∧ P.Works D hq ∧ P.Centered D hq
lemma carry_node {κ : Type} (S : Transfer.Index κ) (D : κ → Tree n Y i.val)
    (h₀ : r ≤ i) (o : κ) (he : S.rate o=0) (hp : ∀ v, 0 ≤ S.rate v)
    (hw : ∀ v, P.Works (D v) i.isLt.le) (hc : P.Centered (D o) i.isLt.le)
    (hf : ∀ A, P.Safe A → L.FitsAll A bg J (S.node D P.value) i.isLt) :
    P.Carries (i.val+1) i.isLt := by
  have h : (S.node D P.value).next 0 = D o := by
    change S.next D 0 = D o
    rw [← he,Index.next_rate]
  have hy : (S.node D P.value).centerValue = P.base := by rw [Tree.centerValue,h,hc.center]
  refine ⟨S.node D P.value,rfl,⟨S.node_legal _ (fun v => (hw v).legal),hf,?_⟩,⟨⟨?_,?_⟩,hy,?_⟩⟩
  · intro A hs β m _ B U p T ord K hK
    refine ⟨(P.joint hK hs h₀).row,fun t => ?_⟩
    change T.JointRows ord (S.next D t) _
    unfold Index.next
    split
    · exact (hw _).joint A hs T hK
    exact T.joint_zero _
  · rintro t ⟨v,rfl⟩; exact hp v
  · rw [h]; exact hc.clean
  intro A hs β m _ B U p T ord K hK
  refine ⟨?_,?_⟩
  · intro k hk y hy' ho
    rw [hy]
    exact P.near hK hs ((hk.trans (T.annulus_zone _ _)).trans (T.zone_le h₀ 0)) hy' ho
  rw [h]
  exact hc.limit A hs T hK
variable [l.NeBot]
lemma carry_rate : P.Carries (r.val+1) r.isLt := by
  choose D hd hw hc using P.releases
  let S := P.R.spectrum P.rate
  refine P.carry_node S D le_rfl P.R.origin (zero_mul _) (fun v =>
    mul_nonneg (P.R.key_pos v) P.rate.le) hw (hc _ rfl) ?_
  intro A hs β m _ B U p T ord K hK
  exact T.fits_index S D hK.band hK.subset (fun v => (hw v).legal)
    (fun v => (hw v).fits A hs T hK) (P.regular hK hs le_rfl) (P.extract hK hs hd)
lemma carry_above (hi : r ≤ i) : P.Carries (i.val+1) i.isLt := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.carry_rate
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have ht : (prev i).val+1 = i.val := by
      have h : i.val ≠ 0 := fun he => hz (Fin.ext he)
      unfold prev; simp only; omega
    have hr : P.Carries i.val i.isLt.le := by simpa only [ht] using ih _ (prev_lt hz) (le_prev hi)
    obtain ⟨D,hd,hw,hc⟩ := hr
    refine P.carry_node (Index.single 0) (fun _ => D) hi.le () rfl (fun _ => le_rfl)
      (fun _ => hw) hc ?_
    intro A hs β m _ B U p T ord K hK
    refine T.fits_single hK.band hK.subset hw.legal (hw.fits A hs T hK) (P.regular hK hs hi.le) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]
theorem family : ∃ D : Tree n Y (n+1), D.root=P.value ∧ D.centerValue=P.base ∧ L.Family bg J D := by
  obtain ⟨D,hd,hw,hc⟩ := P.carry_above (Fin.le_last r)
  refine ⟨D,hd,hc.center,⟨hw.legal,P.safe.mono hw.fits⟩,hc.clean,P.safe.mono hc.limit,
    P.safe.mono hw.joint,?_⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  exact (P.analytic H h).filter_mono (T.zone_le (Fin.le_last r) 0)
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Comparable.Certified
section -- module Hilbert16.Transfer.Side.Index
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
variable {i r : Fin (n+1)} {q : ℕ} {d : ℝ} {W : Point n Y → ℂ}
lemma side_surplus {e : ℝ} (hd : d < e)
    (h : ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
        Expansion.Estimate (T.flank i 0) (T.re i) (T.eval ord W) e) : Expansion.Estimate (L.sideFilter bg J i) (height i) W d := by
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [h] with A ha β m _ B U p T ord K h
  obtain ⟨C,hC⟩ := ha T h
  have hr := ((T.re_large i 0).mono_left (T.flank_le _ _)).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [hC,hr.eventually_ge_atTop C] with x hx hu
  exact hx.trans (Real.exp_le_exp.mpr (show C-e*T.re i x ≤ 0-d*T.re i x by linarith))
theorem SideFit.index_surplus {κ : Type} (a : Index κ) (D : κ → Tree n Y q)
    (hf : ∀ u, Expansion.Subexponential (L.sideFilter bg J i) (height i) (D u).root)
    (ha : ∀ d : ℝ, ∃ s : Finset κ, a.cut d ⊆ s ∧ Expansion.Estimate (L.sideFilter bg J i) (height i)
      (W - ∑ u ∈ s, Expansion.weight (coord i) (-(a.rate u)) * (D u).root) d) :
    L.SideFit bg J (a.node D W) i := by
  refine make fun d => ?_
  let Q := fun u => Expansion.weight (coord i) (-(a.rate u)) * (D u).root
  let k := L.sideFilter bg J i
  obtain ⟨s,hs,hg⟩ := ha d
  have ht : Expansion.Estimate k (height i) (∑ u ∈ s \ a.cut d,Q u) d := by
    refine Expansion.Estimate.sum fun u hu => ?_
    have hd := lt_of_not_ge fun hd => (Finset.mem_sdiff.mp hu).2 ((a.mem_cut _ _).mpr hd)
    have hh : Expansion.Estimate k (height i) (Expansion.weight (coord i) (-(a.rate u))) (a.rate u) :=
      Expansion.weight_bound (Eventually.of_forall fun _ => le_rfl)
    rw [show Q u = (D u).root * Expansion.weight (coord i) (-(a.rate u)) from mul_comm _ _]
    exact hh.mul_subexponential (hf _) hd
  have hh := hg.add ht
  rw [sideTail_index]
  change Expansion.Estimate k _ (W - ∑ u ∈ s, Q u + ∑ u ∈ s \ a.cut d, Q u) d at hh
  rwa [← Finset.sum_sdiff hs,add_comm (∑ u ∈ s \ a.cut d, Q u),sub_add_eq_sub_sub,sub_add_cancel] at hh
variable {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}
lemma side_child_generated (h : q+1 ≤ n+1) (a : Generators q P I)
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) (hc : IsCompact J) :
    Expansion.Subexponential (L.sideFilter bg J (top h)) (height (top h))
      (Tree.generated ((Nat.le_succ q).trans h) a H).root := by
  let k := L.sideFilter bg J (top h)
  let χ := character (rawStack (Y := Y) h)
  let χ' := remaining χ
  have hh : χ' = character (rawStack (Y := Y) ((Nat.le_succ _).trans h)) := by
    unfold χ' χ; rw [remaining_character,rawStack_tail]
  have hu := a.inputs_small χ' (remaining_small (L.side_stack (J := J) bg h).small)
  let f := fun p (x : Point n Y) => H p (x.2,a.inputs χ' x)
  have he : (Tree.generated ((Nat.le_succ q).trans h) a H).root = ∑ p,f p * χ' (.ofAdd (a.shift p)) := by
    rw [generated_root,← hh]; funext x
    simp only [Generators.read,Finset.sum_apply,Pi.mul_apply,mul_comm,f]
  intro d hd
  rw [he]
  refine Expansion.Estimate.sum fun u _ => ?_
  obtain ⟨C,hC⟩ := bounded_compact (fun y hy => ha y hy u) hc (L.side_mem bg J (top h)) hu
  have hw : Expansion.Subexponential k (height (top h)) (f u) :=
    .bounded (hC.mono fun _ hx => hx.1) ((L.side_large bg J _ le_rfl).eventually_ge_atTop 0)
  have hz := L.side_character (J := J) bg h (Exponent.cons 0 (a.shift u)) (r := -d/2)
    (by change -d/2 < 0; linarith)
  exact hz.mul_subexponential hw (by linarith)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Side.Index
section -- module Hilbert16.Transfer.Side.Releases
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {q : ℕ}
public def ReleasesSide (v : P.R.Keys) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  (∀ x ∈ P.valid, P.row v x = D.root x) ∧ P.Works D hq ∧
  L.SideTree bg J D hq ∧ (∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r) D.root) ∧ (v = P.R.origin → P.Centered D hq)
theorem releases_side (v : P.R.Keys) : P.ReleasesSide v r.val r.isLt.le := by
  have ht : (prev r).val+1 = r.val := by
    have h : r.val ≠ 0 := fun he => V.nonzero (Fin.ext he)
    unfold prev; simp only; omega
  suffices P.ReleasesSide v ((prev r).val+1) (prev r).isLt by simpa only [ht] using this
  have sv {C : Type} [Fintype C] (s : C → Exponent ((prev r).val+1))
      {H : C → Space Y V.Slots ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
      ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r)
        (Tree.generated (prev r).isLt (V.book.gen s) H).root := by
    intro K hK hc
    have he : (prev r).val+1+1 ≤ n+1 := by rw [ht]; exact r.isLt
    have hh := side_child_generated (L := L) (bg := bg) he (V.book.gen s) (fun _ hy => ha _ (hK hy)) hc
    rwa [show top he = r from Fin.ext ht] at hh
  by_cases he : v = P.R.origin
  · subst v
    obtain ⟨H,ha,hc,hv⟩ := P.origin_plain
    let s := fun _ : Unit => (0:Exponent ((prev r).val+1))
    let h := (prev r).isLt
    let D := Tree.generated h (V.book.gen s) (fun _ => H)
    have he := center_generated (L := L) (bg := bg) h (V.book.gen s) () (fun _ => Subsingleton.elim _ _)
      rfl (F := fun _ => H) hc (fun _ hy _ => ha _ hy)
    refine ⟨D,?_,P.works_read s (fun _ hy _ => ha _ hy),
      SideTree.generated L bg h _ (fun _ hy _ => ha _ hy),sv s (fun _ hy _ => ha _ hy),fun _ =>
      ⟨he.1,he.2.1,fun A h => he.2.2 A h.1 h.2.2.2⟩⟩
    intro x hx
    change P.row _ x = ∑ _u : Unit, Catalogue.word (prev r) 0 x * H (V.book.args x)
    simpa using hv _ hx
  obtain ⟨C,_,s,H,ha,hv⟩ := P.row_read v
  exact ⟨Tree.generated (prev r).isLt (V.book.gen s) H,hv,P.works_read s ha,
    SideTree.generated L bg _ _ ha,sv s ha,fun h => (he h).elim⟩
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Side.Releases
section -- module Hilbert16.Transfer.Side.ComparableRows
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
lemma side_value (hi : r ≤ i) (hk : K ⊆ J) :
    Expansion.Subexponential (L.sideFilter bg K i) (height i) P.value := by
  intro a ha
  refine side_surplus (neg_lt_zero.mpr ha) ?_
  filter_upwards [P.safe] with A hs β m _ B U p T ord H hx
  have h := hx.mono hk
  let C := ∑' w,F.B.weightOf w
  refine ⟨C,Eventually.filter_mono ((T.flank_le _ _).trans (T.zone_le hi 0)) ?_⟩
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.region h hs] with x hy hv
  exact ((P.admits.endpoint hv (h.subset hy)).2).trans
    (by simp only [zero_mul,sub_zero]; linarith [Real.add_one_le_exp C] : C ≤ Real.exp (C-0*T.re i x))
theorem side_extract (hk : K ⊆ J) {D : P.R.Keys → Tree n Y r.val}
    (hd : ∀ v x, x ∈ P.valid → P.row v x = (D v).root x)
    (e : ℝ) : ∃ s : Finset P.R.Keys,
    (P.R.spectrum P.rate).cut e ⊆ s ∧
      Expansion.Estimate (L.sideFilter bg K r) (height r) (P.value -
        ∑ v ∈ s, Expansion.weight (coord r) (-(P.R.spectrum P.rate).rate v) * (D v).root) e := by
  let d := e+1
  have he : e < d := lt_add_one _
  have hp := P.rate
  let H := 8*|d|/P.ρ
  have h₀ : 0 ≤ H := by unfold H; positivity
  have ht : H*P.ρ=8*|d| := div_mul_cancel₀ _ hp.ne'
  let S := P.R.spectrum P.rate
  refine ⟨S.cut (H*P.ρ),fun v hv => (S.mem_cut _ _).mpr (((S.mem_cut _ _).mp hv).trans ?_),?_⟩
  · rw [ht]; linarith [le_abs_self d,abs_nonneg d]
  refine side_surplus he ?_
  filter_upwards [P.safe] with A hs β m _ B U p T ord N hu
  have h := hu.mono hk
  have hle : d ≤ H*P.ρ/8 := by rw [ht]; linarith [le_abs_self d]
  obtain ⟨C,hC⟩ := (P.estimate h hs h₀).weaken ((T.re_large r 0).eventually_ge_atTop 0) hle
  refine ⟨C,Eventually.filter_mono (T.flank_le _ _) ?_⟩
  filter_upwards [hC,P.point_valid h,P.region h hs] with x h' hx hz
  have ha : T.eval ord (P.truncate H) x = (∑ v ∈ S.cut (H*P.ρ),
      Expansion.weight (T.Z r) (-(P.R.spectrum P.rate).rate v) * T.eval ord (D v).root) x := by
    change F.truncate _ _ (P.coords (T.point ord x)) = _
    rw [P.rows H _ (P.Q_ne hz),Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hd _ _ hx]
    simp only [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg]
    rfl
  simp only [Pi.sub_apply,ha,Finset.sum_apply,Pi.mul_apply] at h'
  simp only [Moving.eval,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply]
  exact h'
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Side.ComparableRows
section -- module Hilbert16.Transfer.Side.Comparable
noncomputable section
namespace Hilbert16.Flags.Layout
open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ}
public def CarriesSide (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  D.root = P.value ∧ L.SideTree bg J D hq ∧ P.Works D hq ∧ P.Centered D hq
lemma carry_node_side {κ : Type} (S : Transfer.Index κ) (D : κ → Tree n Y i.val)
    (h₀ : r ≤ i) (o : κ) (he : S.rate o=0) (hp : ∀ v, 0 ≤ S.rate v)
    (hw : ∀ v, P.Works (D v) i.isLt.le) (hc : P.Centered (D o) i.isLt.le)
    (hs : L.SideTree bg J (S.node D P.value) i.isLt)
    (hf : ∀ A, P.Safe A → L.FitsAll A bg J (S.node D P.value) i.isLt) :
    P.CarriesSide (i.val+1) i.isLt := by
  have h : (S.node D P.value).next 0 = D o := by
    change S.next D 0 = D o
    rw [← he,Index.next_rate]
  have hy : (S.node D P.value).centerValue = P.base := by rw [Tree.centerValue,h,hc.center]
  refine ⟨S.node D P.value,rfl,hs,⟨S.node_legal _ (fun v => (hw v).legal),hf,?_⟩,⟨⟨?_,?_⟩,hy,?_⟩⟩
  · intro A hs β m _ B U p T ord K hK
    refine ⟨(P.joint hK hs h₀).row,fun t => ?_⟩
    change T.JointRows ord (S.next D t) _
    unfold Index.next
    split
    · exact (hw _).joint A hs T hK
    exact T.joint_zero _
  · rintro t ⟨v,rfl⟩; exact hp v
  · rw [h]; exact hc.clean
  intro A hs β m _ B U p T ord K hK
  refine ⟨?_,?_⟩
  · intro k hk y hy' ho
    rw [hy]
    exact P.near hK hs ((hk.trans (T.annulus_zone _ _)).trans (T.zone_le h₀ 0)) hy' ho
  rw [h]
  exact hc.limit A hs T hK
variable [l.NeBot]
lemma carry_rate_side : P.CarriesSide (r.val+1) r.isLt := by
  choose D hd hw hsd hsub hc using P.releases_side
  let S := P.R.spectrum P.rate
  refine P.carry_node_side S D le_rfl P.R.origin (zero_mul _) (fun v =>
    mul_nonneg (P.R.key_pos v) P.rate.le) hw (hc _ rfl) ?_ ?_
  · exact SideTree.index S (fun K hk hc => SideFit.index_surplus S D (fun v => hsub v K hk hc) (P.side_extract hk hd)) hsd
  intro A hs β m _ B U p T ord K hK
  exact T.fits_index S D hK.band hK.subset (fun v => (hw v).legal)
    (fun v => (hw v).fits A hs T hK) (P.regular hK hs le_rfl) (P.extract hK hs hd)
lemma carry_above_side (hi : r ≤ i) : P.CarriesSide (i.val+1) i.isLt := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.carry_rate_side
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have ht : (prev i).val+1 = i.val := by
      have h : i.val ≠ 0 := fun he => hz (Fin.ext he)
      unfold prev; simp only; omega
    have hr : P.CarriesSide i.val i.isLt.le := by simpa only [ht] using ih _ (prev_lt hz) (le_prev hi)
    obtain ⟨D,hd,hsd,hw,hc⟩ := hr
    refine P.carry_node_side (Index.single 0) (fun _ => D) hi.le () rfl (fun _ => le_rfl)
      (fun _ => hw) hc ?_ ?_
    · exact SideTree.index _ (fun _ hk _ => SideFit.single_zero D hd (P.side_value hi.le hk)) (fun _ => hsd)
    intro A hs β m _ B U p T ord K hK
    refine T.fits_single hK.band hK.subset hw.legal (hw.fits A hs T hK) (P.regular hK hs hi.le) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]
theorem side_family : ∃ D : Tree n Y (n+1), D.root=P.value ∧ D.centerValue=P.base ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl := by
  obtain ⟨D,hd,hsd,hw,hc⟩ := P.carry_above_side (Fin.le_last r)
  refine ⟨D,hd,hc.center,⟨⟨hw.legal,P.safe.mono hw.fits⟩,hc.clean,P.safe.mono hc.limit,
    P.safe.mono hw.joint,?_⟩,hsd⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  exact (P.analytic H h).filter_mono (T.zone_le (Fin.le_last r) 0)
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Transfer.Side.Comparable
section -- module Hilbert16.Flags.Freezing.Slope
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {i r : Fin (n+1)} {M A B U p e : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}
  {V : L.View bg J r} {I : Type} {S : Cluster.Letters I} {F : Cluster.Family S J}
namespace Comparable
variable (P : Comparable V F)
lemma delta_high : P.Δ = P.E.high r 0 := by
  funext w
  simp [Δ,View.Clock.high]
lemma halo_region [m.NeBot] (ho : T.Inputs bg J K ord) (hs : P.Safe A) (hi : r ≤ i) (e : ℝ) :
    ∀ᶠ v in T.halo ord i e,P.R.Zone (P.slope v.2) (P.Q v.2) := by
  have hp := P.R.pos
  have hk := P.R.kpos
  have ht := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hq := P.D.high_domain ho hs.1 (hs.2.1.trans (half_lt_self P.rate))
  have hd := (hq.pull ht).nearby (P.D.high_gap ho hi P.ρ e)
  have ha := ((P.slope_zero ho).norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/8)
  obtain ⟨c,hc,hc'⟩ := exists_between hs.2.2.1
  have hC : 0 < P.ρ/8-P.R.K*c := by rw [lt_div_iff₀ (by positivity)] at hc';linarith
  have hv := ((T.re_large r 0).const_mul_atTop hC).eventually_gt_atTop (1+P.R.K)
  have hE := P.E.high_halo ho hi 0 e
  rw [← P.delta_high] at hE
  filter_upwards [ht.eventually (P.lower ho hs),ht.eventually ((P.diverges ho hs).eventually_gt_atTop 1),
    ht.eventually ha,ht.eventually (P.E.low_real ho hs.1 hc),ht.eventually hv,hd.cone.eventually_gt_atTop (16/F.A),
    hd.large.eventually_gt_atTop (16*P.R.K+2),P.D.high_halo ho hi P.ρ e,hE]
    with v hV hX hS hY hU hL hz hQ hD
  let z := P.Q v.2
  let x := T.eval ord P.Q v.1
  let d := P.Δ v.2
  let y := T.eval ord P.Δ v.1
  have hQ : ‖z-x‖ ≤ 1 := hQ.2
  have hD : ‖d-y‖ ≤ 1 := hD.2
  have h₁ := (Complex.abs_re_le_norm (z-x)).trans hQ
  have h₂ := (Complex.abs_re_le_norm (d-y)).trans hD
  rw [Complex.sub_re,abs_le] at h₁
  rw [Complex.sub_re] at h₂
  change 1 < x.re at hX
  change 16*P.R.K+2 < ‖z‖ at hz
  have hpos : 0 < z.re := by linarith [h₁.1]
  have hn : z ≠ 0 := by intro he; simp [he] at hpos
  have hn' : x ≠ 0 := by intro he; rw [he] at hX;norm_num at hX
  change P.R.Zone (d/z) z
  refine ⟨hpos,?_,?_,?_⟩
  · change P.R.K*‖y/x‖ < 1/8 at hS
    rw [norm_div,← mul_div_assoc,div_lt_iff₀ (norm_pos_iff.mpr hn')] at hS
    rw [norm_div,← mul_div_assoc,div_lt_iff₀ (norm_pos_iff.mpr hn)]
    have ha : ‖d‖ ≤ ‖y‖+1 := by linarith [norm_sub_norm_le d y]
    rw [norm_sub_rev] at hQ
    linarith [mul_le_mul_of_nonneg_left ha hk.le,norm_sub_norm_le x z]
  · rw [div_mul_cancel₀ _ hn]
    change |y.re| < c*T.re r v.1 at hY
    change P.ρ/2*T.re r v.1 ≤ x.re at hV
    have hh : |d.re| ≤ |y.re|+1 := by linarith [abs_sub_abs_le_abs_sub d.re y.re]
    linarith [mul_le_mul_of_nonneg_left hh hk.le,mul_le_mul_of_nonneg_left hY.le hk.le,h₁.1]
  change 16/F.A < z.re/Real.log (2+‖z‖) at hL
  have hl := Real.log_pos (show 1 < 2+‖z‖ by linarith [norm_nonneg z])
  rw [div_lt_div_iff₀ hp hl] at hL
  have hv := Real.exp_lt_exp.mpr (show Real.log (2+‖z‖) < z.re*F.A/16 by linarith)
  rw [Real.exp_log (by positivity)] at hv
  linarith
theorem freezing_value [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (hJ : IsOpen J) (hs : ∀ A ≥ M,P.Safe A) (hi : r ≤ i) : L.FreezingOn M bg J i P.value := by
  refine FreezingOn.of_halo (G := P.value) (fun z _ => ?_) ?_
  · simp only [value,comp_apply,coords,slope,Q,P.delta_high,View.Clock.high_lowerPoint _ hi];rfl
  intro β m _ A B U p T ord K hA ho
  refine .of_forall fun e => ?_
  let C := ∑' w, F.B.weightOf w
  refine ⟨|C|,?_⟩
  filter_upwards [P.halo_region ho (hs A hA) hi e,ho.band.halo_open i e hJ ho.subset,
    (T.halo_large ord i e).eventually_ge_atTop 0] with v hv hy hu
  refine ⟨P.hol (u := id) hy hv (fun j _ => ?_) analyticAt_snd,
    (P.admits.endpoint hv hy).2.trans (jet_const_cost (le_add_of_nonneg_right hu) C)⟩
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt _).comp analyticAt_fst
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Slope
section -- module Hilbert16.Flags.Freezing.Comparable
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {i r : Fin (n+1)} {M A B U p e : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}
  {V : L.View bg J r} {I : Type} {S : Cluster.Letters I} {F : Cluster.Family S J}
namespace Comparable
variable (P : Comparable V F)
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
public def ReleasesFrozen (M : ℝ) (v : P.R.Keys) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  (∀ x ∈ P.valid, P.row v x = D.root x) ∧ P.Works D hq ∧
  L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq ∧ (∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r) D.root) ∧ (v = P.R.origin → P.Centered D hq)
theorem releases_frozen [l.NeBot] (hM : ∀ A ≥ M,P.Safe A) (v : P.R.Keys) : P.ReleasesFrozen M v r.val r.isLt.le := by
  have ht : (prev r).val+1 = r.val := by
    have h : r.val ≠ 0 := fun he => V.nonzero (Fin.ext he)
    unfold prev; simp only; omega
  suffices P.ReleasesFrozen M v ((prev r).val+1) (prev r).isLt by simpa only [ht] using this
  have sv {C : Type} [Fintype C] (s : C → Exponent ((prev r).val+1))
      {H : C → Space Y V.Slots ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
      ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r)
        (Tree.generated (prev r).isLt (V.book.gen s) H).root := by
    intro K hK hc
    have he : (prev r).val+1+1 ≤ n+1 := by rw [ht]; exact r.isLt
    have hh := side_child_generated (L := L) (bg := bg) he (V.book.gen s) (fun _ hy => ha _ (hK hy)) hc
    rwa [show top he = r from Fin.ext ht] at hh
  have sf {C : Type} [Fintype C] (s : C → Exponent ((prev r).val+1))
      {H : C → Space Y V.Slots ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
      L.FreezingOnTree M bg J (Tree.generated (prev r).isLt (V.book.gen s) H) (prev r).isLt :=
    FreezingOnTree.generated (hM M le_rfl).1 _ _ (fun A hA => (hM A hA).2.2.2) ha
  by_cases he : v = P.R.origin
  · subst v
    obtain ⟨H,ha,hc,hv⟩ := P.origin_plain
    let s := fun _ : Unit => (0:Exponent ((prev r).val+1))
    let h := (prev r).isLt
    let D := Tree.generated h (V.book.gen s) (fun _ => H)
    have he := center_generated (L := L) (bg := bg) h (V.book.gen s) () (fun _ => Subsingleton.elim _ _)
      rfl (F := fun _ => H) hc (fun _ hy _ => ha _ hy)
    refine ⟨D,?_,P.works_read s (fun _ hy _ => ha _ hy),
      SideTree.generated L bg h _ (fun _ hy _ => ha _ hy),sf s (fun _ hy _ => ha _ hy),sv s (fun _ hy _ => ha _ hy),fun _ =>
      ⟨he.1,he.2.1,fun A h => he.2.2 A h.1 h.2.2.2⟩⟩
    intro x hx
    change P.row _ x = ∑ _u : Unit, Catalogue.word (prev r) 0 x * H (V.book.args x)
    simpa using hv _ hx
  obtain ⟨C,_,s,H,ha,hv⟩ := P.row_read v
  exact ⟨Tree.generated (prev r).isLt (V.book.gen s) H,hv,P.works_read s ha,
    SideTree.generated L bg _ _ ha,sf s ha,sv s ha,fun h => (he h).elim⟩
public def CarriesFrozen (M : ℝ) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  D.root = P.value ∧ L.SideTree bg J D hq ∧ L.FreezingOnTree M bg J D hq ∧ P.Works D hq ∧ P.Centered D hq
variable (hJ : IsOpen J) (hM : ∀ A ≥ M,P.Safe A)
include hJ hM
lemma carry_node_frozen {κ : Type} (S : Transfer.Index κ) (D : κ → Tree n Y i.val)
    (h₀ : r ≤ i) (o : κ) (he : S.rate o=0) (hp : ∀ v, 0 ≤ S.rate v)
    (hw : ∀ v, P.Works (D v) i.isLt.le) (hc : P.Centered (D o) i.isLt.le)
    (hu : ∀ v,L.FreezingOnTree M bg J (D v) i.isLt.le)
    (hs : L.SideTree bg J (S.node D P.value) i.isLt)
    (hf : ∀ A, P.Safe A → L.FitsAll A bg J (S.node D P.value) i.isLt) :
    P.CarriesFrozen M (i.val+1) i.isLt := by
  have h : (S.node D P.value).next 0 = D o := by
    change S.next D 0 = D o
    rw [← he,Index.next_rate]
  have hy : (S.node D P.value).centerValue = P.base := by rw [Tree.centerValue,h,hc.center]
  refine ⟨S.node D P.value,rfl,hs,FreezingOnTree.index _ (P.freezing_value hJ hM h₀) hu,⟨S.node_legal _ (fun v => (hw v).legal),hf,?_⟩,⟨⟨?_,?_⟩,hy,?_⟩⟩
  · intro A hs β m _ B U p T ord K hK
    refine ⟨(P.joint hK hs h₀).row,fun t => ?_⟩
    change T.JointRows ord (S.next D t) _
    unfold Index.next
    split
    · exact (hw _).joint A hs T hK
    exact T.joint_zero _
  · rintro t ⟨v,rfl⟩; exact hp v
  · rw [h]; exact hc.clean
  intro A hs β m _ B U p T ord K hK
  refine ⟨?_,?_⟩
  · intro k hk y hy' ho
    rw [hy]
    exact P.near hK hs ((hk.trans (T.annulus_zone _ _)).trans (T.zone_le h₀ 0)) hy' ho
  rw [h]
  exact hc.limit A hs T hK
variable [l.NeBot]
lemma carry_rate_frozen : P.CarriesFrozen M (r.val+1) r.isLt := by
  choose D hd hw hsd hu hsub hc using P.releases_frozen hM
  let S := P.R.spectrum P.rate
  refine P.carry_node_frozen hJ hM S D le_rfl P.R.origin (zero_mul _) (fun v =>
    mul_nonneg (P.R.key_pos v) P.rate.le) hw (hc _ rfl) hu ?_ ?_
  · exact SideTree.index S (fun K hk hc => SideFit.index_surplus S D (fun v => hsub v K hk hc) (P.side_extract hk hd)) hsd
  intro A hs β m _ B U p T ord K hK
  exact T.fits_index S D hK.band hK.subset (fun v => (hw v).legal)
    (fun v => (hw v).fits A hs T hK) (P.regular hK hs le_rfl) (P.extract hK hs hd)
lemma carry_above_frozen (hi : r ≤ i) : P.CarriesFrozen M (i.val+1) i.isLt := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact P.carry_rate_frozen hJ hM
    have hz := ((Fin.zero_le _).trans_lt hi).ne'
    have ht : (prev i).val+1 = i.val := by
      have h : i.val ≠ 0 := fun he => hz (Fin.ext he)
      unfold prev; simp only; omega
    have hr : P.CarriesFrozen M i.val i.isLt.le := by simpa only [ht] using ih _ (prev_lt hz) (le_prev hi)
    obtain ⟨D,hd,hsd,hu,hw,hc⟩ := hr
    refine P.carry_node_frozen hJ hM (Index.single 0) (fun _ => D) hi.le () rfl (fun _ => le_rfl)
      (fun _ => hw) hc (fun _ => hu) ?_ ?_
    · exact SideTree.index _ (fun _ hk _ => SideFit.single_zero D hd (P.side_value hi.le hk)) (fun _ => hsd)
    intro A hs β m _ B U p T ord K hK
    refine T.fits_single hK.band hK.subset hw.legal (hw.fits A hs T hK) (P.regular hK hs hi.le) 0 ?_
    rw [hd]
    funext x
    simp [Expansion.weight]
theorem freezing_family : ∃ D : Tree n Y (n+1), D.root=P.value ∧ D.centerValue=P.base ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl ∧ L.FreezingOnTree M bg J D le_rfl := by
  obtain ⟨D,hd,hsd,hu,hw,hc⟩ := P.carry_above_frozen hJ hM (Fin.le_last r)
  refine ⟨D,hd,hc.center,⟨⟨hw.legal,P.safe.mono hw.fits⟩,hc.clean,P.safe.mono hc.limit,
    P.safe.mono hw.joint,?_⟩,hsd,hu⟩
  rw [hd]
  filter_upwards [P.safe] with A h
  intro β m _ B U p T ord K H
  exact (P.analytic H h).filter_mono (T.zone_le (Fin.le_last r) 0)
end Comparable
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Comparable
section -- module Hilbert16.Flags.Splice
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
variable {n q : ℕ} {Y : Type}
public def switchRow (f g : Point n Y → ℂ) (x : Point n Y) := if sign x then f x else g x
public def splice : {q : ℕ} → Tree n Y q → Tree n Y q → Tree n Y q
  | 0,D,E => .pair (fun σ => if σ then D.values true else E.values false)
  | _+1,D,E => .step (switchRow D.root E.root) (D.support.union E.support)
    (fun t => splice (D.next t) (E.next t))
@[simp] lemma splice_root (D E : Tree n Y q) : (D.splice E).root = switchRow D.root E.root := by
  cases q with
  | zero =>
    cases D; cases E
    funext x
    simp only [splice,values,root,switchRow]
    cases sign x <;> rfl
  | succ q => rfl
@[simp] lemma splice_next (D E : Tree n Y (q+1)) (t : ℝ) : (D.splice E).next t = (D.next t).splice (E.next t) := rfl
lemma splice_sideArray (D E : Tree n Y q) (σ : Bool) (w : List ℝ) :
    (D.splice E).sideArray σ w = if σ then D.sideArray true w else E.sideArray false w := by
  induction q generalizing w with
  | zero => cases D; cases E; cases w <;> cases σ <;> rfl
  | succ q ih =>
    cases w with
    | nil => cases D; cases E; cases σ <;> rfl
    | cons t w => rw [sideArray_next,splice_next,ih,sideArray_next,sideArray_next]
@[simp] lemma splice_center (D E : Tree n Y q) : (D.splice E).centerValue = D.centerValue := by
  rw [center_array,center_array]
  exact splice_sideArray D E true _
@[simp] lemma splice_zero : (0 : Tree n Y q).splice 0 = 0 := by
  induction q with
  | zero => unfold splice; congr 1; funext σ; cases σ <;> rfl
  | succ q ih =>
    rw [splice,zero_step]
    simp only [support,Support.union_zero,next,ih]
    congr 1
    funext x
    simp [switchRow,root]
variable {D E : Tree n Y q}
lemma Clean.splice (hd : D.Clean) (he : E.Clean) (h : D.centerValue = E.centerValue) :
    (D.splice E).Clean := by
  induction q with
  | zero => exact he.trans h.symm
  | succ q ih =>
    exact ⟨fun _ h => h.elim (fun h => hd.1 h) (fun h => he.1 h),ih hd.2 he.2 h⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
theorem Legal.splice (hd : D.Legal J) (he : E.Legal J) : (D.splice E).Legal J := by
  induction q with
  | zero =>
    cases D; cases E
    intro σ
    cases σ
    · exact he false
    exact hd true
  | succ q ih =>
    refine ⟨fun t ht => ?_,fun t => ih (hd.unroll.2 _) (he.unroll.2 _)⟩
    change (D.next t).splice (E.next t) = 0
    rw [hd.unroll.1 _ (fun h => ht (.inl h)),he.unroll.1 _ (fun h => ht (.inr h)),splice_zero]
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer Tree
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
  {D E : Tree n Y (q+1)}
lemma sideTail_splice (hd : D.Legal J) (he : E.Legal J) (i : Fin (n+1)) (r : ℝ) :
    sideTail i (D.splice E) r = switchRow (sideTail i D r) (sideTail i E r) := by
  let I := (D.splice E).support
  have hx (F : Tree n Y (q+1)) (hf : F.Legal J) (hs : F.support.set ⊆ I.set) :
      sideTail i F r = F.root - ∑ t ∈ I.cut r,sidePiece i F t := by
    unfold sideTail
    congr 1
    refine Finset.sum_subset (fun _ ht => Support.mem_cut.mpr ⟨hs (Support.mem_cut.mp ht).1,(Support.mem_cut.mp ht).2⟩)
      (fun t ht hn => ?_)
    have hh : t ∉ F.support.set := fun h => hn (Support.mem_cut.mpr ⟨h,(Support.mem_cut.mp ht).2⟩)
    simp [sidePiece,hf.unroll.1 _ hh]
  rw [hx D hd subset_union_left,hx E he subset_union_right]
  funext x
  simp only [sideTail,Pi.sub_apply,Finset.sum_apply,sidePiece,Pi.mul_apply,splice_next,splice_root,switchRow]
  cases sign x <;> rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Splice
section -- module Hilbert16.Flags.Freezing.Splice
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}
variable {k : ℕ}
omit [NormedSpace ℂ Y] in
lemma jetSize.congr {G : Point n Y → ℂ} (h : F =ᶠ[𝓝 z] G) (N) : jetSize N F z = jetSize N G z := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
omit [NormedSpace ℝ Y] [NormedSpace ℂ Y] [NormedAddCommGroup Y] in
lemma lower_sign (i : Fin (n+1)) (z : Point n Y) : Tree.sign (lowerPoint i z) = Tree.sign z := by
  simp [Tree.sign,lowerPoint]
public def RowFormula.choose (S : Bool → RowFormula n Y) : RowFormula n Y where
  live z := (S (Tree.sign z)).live z
  frozen z := (S (Tree.sign z)).frozen z
theorem FrozenAt.choose {G : Bool → Point n Y → ℂ} {P : Bool → RowFormula n Y}
    (h : ∀ j,L.FrozenAt bg i (G j) (P j) N r C z) (hz : (z.1 0).im ≠ 0) :
    L.FrozenAt bg i (fun w => G (Tree.sign w) w) (RowFormula.choose P) N r C z := by
  let a := lowerPoint i z
  let b := Tree.sign z
  have he : Tree.sign =ᶠ[𝓝 a] fun _ => b := by
    have hn : (a.1 0).im ≠ 0 := by simpa [a,lowerPoint] using hz
    simpa only [a,lower_sign] using Tree.sign_local hn
  let S := RowFormula.choose P
  have hl : S.live =ᶠ[𝓝 a] (P b).live := he.mono fun w hw => congrArg (fun j => (P j).live w) hw
  have hh := h b
  refine ⟨?_,hh.smooth.congr_of_eventuallyEq hl,hh.hol,hl.eq_of_nhds.trans hh.agrees,
    (jetSize.congr hl N).le.trans hh.growth,?_⟩
  · filter_upwards [he,hh.reads,hl] with w hw h' hh' v hv hq
    have ht : Tree.sign v = b := by rw [← lower_sign i v,hq]; exact hw
    exact (congrArg (fun j => G j v) ht).trans ((h' v hv hq).trans hh'.symm)
  have hq : S.live-S.frozen z =ᶠ[𝓝 a] (P b).live-(P b).frozen z := hl.sub .rfl
  exact (jetSize.congr hq N).symm ▸ hh.error
lemma Moving.active_sign [m.NeBot] (T : L.Moving m A B U p) (hi : i < Fin.last n)
    (he : e ∈ Ioc (0:ℝ) 1) (k : ℕ) : ∀ᶠ x in T.points k (T.active i e),(T.Z 0 x).im ≠ 0 := by
  have ht := ((T.active_zone i e k).trans (T.zone_le (Fin.zero_le i) k)).trans (T.sectors k 0)
  filter_upwards [(T.here k (T.annulus i)).filter_mono (T.active_annulus i k he),
    (T.Z_sign 0 k).filter_mono ht] with x hx hs hn
  have hh := hx.1.2 _ hi
  rw [TestPath.breadth,hs.2.mp hn,abs_zero,zero_mul] at hh
  norm_num at hh
theorem FreezingSince.choose {G : Bool → Point n Y → ℂ} (h : ∀ j,L.FreezingSince k M bg J i (G j))
    (hi : i < Fin.last n) : L.FreezingSince k M bg J i (fun w => G (Tree.sign w) w) := by
  choose S hs hh using h
  refine ⟨RowFormula.choose S,fun z y => hs (Tree.sign (z,y)) z y,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [eventually_all.mpr (fun j => hh j A hA T ho),TestPath.small_parameters one_pos] with e hh he N
  obtain ⟨r,hr,C,_,hC⟩ := T.freeze_simul_since (fun j => hh j N)
  exact ⟨r,hr,C,(hC.and (T.active_sign hi he k)).mono fun x hx => FrozenAt.choose hx.1 hx.2⟩
lemma FreezingSince.switch {G : Point n Y → ℂ} (hF : L.FreezingSince k M bg J i F)
    (hG : L.FreezingSince k M bg J i G) (hi : i < Fin.last n) :
    L.FreezingSince k M bg J i (Tree.switchRow F G) := by
  let H := fun (j : Bool) w => if j then F w else G w
  exact FreezingSince.choose (G := H) (fun j => by cases j <;> assumption) hi
theorem FreezingSinceTree.splice {D E : Tree n Y q} {h : q ≤ n+1} (hd : L.FreezingSinceTree k M bg J D h)
    (he : L.FreezingSinceTree k M bg J E h) (hq : q ≤ n) : L.FreezingSinceTree k M bg J (D.splice E) h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hd.1.switch he.1 hq,fun t => ih (hd.2 t) (he.2 t) (by omega)⟩
theorem FreezingOnTree.splice {D E : Tree n Y q} {h : q ≤ n+1}
    (hd : L.FreezingOnTree M bg J D h) (he : L.FreezingOnTree M bg J E h) (hq : q ≤ n) :
    L.FreezingOnTree M bg J (D.splice E) h := ((hd.since 0).splice (he.since 0) hq).on
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Freezing.Splice
section -- module Hilbert16.Flags.LandingTrial
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
open scoped ComplexConjugate
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : 0 ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ))
include hc hA hp hd in
theorem Landing.discs_le (h : P.Landing bg y T φ d) (hu : 0 < U) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),discs (T.part A p i δ) ((T.heightPow) d) ≤ (((T.sweep bg v ((T.heightPow) d)))).part A (p+1) i U := by
  obtain ⟨C,hC⟩ := h.seed.recedes
  have hm : ∀ᶠ x in m,(T.heightPow) d x ≤ 1*|(request d (φ x) (T.place x) (T.ord x)).place.im|^(d+3) :=
    .of_forall fun _ => by rw [one_mul];exact le_rfl
  filter_upwards [TestPath.small_parameters (half_pos hu)] with δ hδ
  exact h.target.part_discs hC hc.analytic hc.symm v hm hA hp (lt_add_one p) hd hδ.1.le (hδ.2.trans_lt (half_lt_self hu))
include hc hA hp hd in
theorem Landing.carries (h : P.Landing bg y T φ d) (he : Carries T A p i e) :
    Carries ((T.sweep bg v ((T.heightPow) d))) A (p+1) i (discs e ((T.heightPow) d)) := by
  intro δ hδ
  have hh := h.discs_le (v:=v) (i:=i) hc hA hp hd hδ
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and hh).exists
  exact (discs.mono_base (he t ht)).trans hh
include hc hA hp hd in
theorem Landing.probe (h : P.Landing bg y T φ d) (he : Carries T A p i e)
    {κ : Type} {μ : Filter κ} {g : κ→β} {f' : κ→ℂ}
    (hg : Tendsto g μ e) (ht : ∀ᶠ x in μ,‖f' x‖ ≤ (T.heightPow) d (g x)) :
    ∀ δ>0,Tendsto (fun x => (g x,f' x)) μ ((((T.sweep bg v ((T.heightPow) d)))).part A (p+1) i δ) := by
  have hm : Tendsto (fun x => (g x,f' x)) μ (discs e ((T.heightPow) d)) := by
    intro S hS
    exact ((hg.eventually (discs.every.mp hS)).and ht).mono fun _ h => h.1 _ h.2
  exact fun δ hδ => hm.mono_right (h.carries hc hA hp hd he δ hδ)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.LandingTrial
section -- module Hilbert16.Flags.ProfileSnapshots
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
public structure Snapshot (α : Type) (n : ℕ) (ι : Type) where
  anchor : α
  place : ℂ
  ray : ℂ → ι → ℂ
  path : Fin (n+1) → ℂ → ℂ
  ord : ι → ℂ
public def frameAt (T : L.TargetFamily m B (Y:=ι→ℂ)) (φ : β → ℂ → ((ι → ℂ))) (x : β) : Snapshot α n ι :=
  ⟨T.anchor x,T.place x,φ x,T.background x,T.ord x⟩
variable (P L B bg y d)
public def pool : Filter (Snapshot α n ι) where
  sets := {s | ∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ((ι → ℂ))},
    P.Landing bg y T φ (d+1) → ∀ᶠ x in m,frameAt T φ x ∈ s}
  univ_sets := @fun _ _ _ _ _ => univ_mem
  sets_of_superset := @fun _ _ h he _ _ _ _ hφ => (h hφ).mono fun _ x => he x
  inter_sets := @fun _ _ h he _ _ _ _ hφ => (h hφ).and (he hφ)
public def joint := P.pool L B bg y d ⊓ comap Snapshot.anchor l
public def universeSample : L.TargetFamily ((P.joint L B bg y d)) B (Y:=ι→ℂ) where
  anchor := Snapshot.anchor
  place := Snapshot.place
  far := Or.inl (tendsto_comap.mono_left inf_le_right)
  lower := by
    refine Filter.Eventually.filter_mono inf_le_left ?_
    exact @fun _ _ T _ _ => T.lower
  background := Snapshot.path
  ord := Snapshot.ord
variable {P L B bg y d}
theorem Landing.pooled (h : P.Landing bg y T φ (d+1)) : Tendsto (frameAt T φ) m ((P.pool L B bg y d)) :=
  fun _ hu => hu h
theorem joint_eventually {Q : Snapshot α n ι → Prop}
    (h : ∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ((ι → ℂ))},
       P.Landing bg y T φ (d+1) → ∀ᶠ x in m,Q (frameAt T φ x)) :
    ∀ᶠ x in (P.joint L B bg y d),Q x := by
  refine Filter.Eventually.filter_mono inf_le_left ?_
  exact @h
theorem joint_limit {E : Type} {G : Snapshot α n ι → E} {k' : Filter E}
    (h : ∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ((ι → ℂ))},
       P.Landing bg y T φ (d+1) → Tendsto (G ∘ frameAt T φ) m k') :
    Tendsto G ((P.joint L B bg y d)) k' := fun _ hs => joint_eventually fun hT => h hT hs
theorem universeSample_origin (hd : 0 < d) :
    P.Origin bg y (P.universeSample L B bg y d) Snapshot.ray d := by
  refine ⟨tendsto_comap.mono_left inf_le_right,joint_eventually (fun h => h.trace),?_,?_⟩
  · exact ⟨joint_eventually (fun h => h.seed.regular),joint_limit (fun h => h.seed.value),
      fun k hk he => joint_limit (fun h => h.seed.jets k hk (by omega)),
      joint_limit (fun h => h.seed.height),2,joint_eventually (fun h => seed_uniform h.seed)⟩
  refine ⟨hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  apply joint_eventually
  intro β m T φ h
  exact h.target.reach.mono fun _ ht => ⟨ht.target,ht.center,ht.speed⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileSnapshots
section -- module Hilbert16.Flags.ProfilePins
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
public def Pinned (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (y : ι → ℝ)
    (B A p : ℝ) (d : ℕ) (W : Set α) (Q : Fin (n+1) → (Snapshot α n ι) → Prop) :=
  ∀ i,∃ δ>0,∀ {β : Type} {m : Filter β} {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ((ι → ℂ))},
    P.Landing bg y T φ d → (∀ᶠ x in m,T.anchor x ∈ W) → ∀ᶠ x in T.part A p i δ,Q i (frameAt T φ x)
variable {W : Set α} {Q : Fin (n+1) → Snapshot α n ι → Prop}
theorem Pinned.test (h : P.Pinned L bg y B A p d W Q) (ht : P.Landing bg y T φ d)
    (ha : ∀ᶠ x in m,T.anchor x ∈ W) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,Q i (frameAt T φ x) := by
  obtain ⟨δ,hδ,h⟩ := h i
  exact (TestPath.small_parameters hδ).mono fun _ hu => (h ht ha).filter_mono (part_mono hu.2)
theorem pin_sample (h : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in ((P.universeSample L B bg y d)).part A p i δ,Q i x) :
    ∃ W ∈ l,P.Pinned L bg y B A p (d+1) W Q := by
  let R (i : Fin (n+1)) (δ : ℝ) (x : (Snapshot α n ι)) := x.place ∈ L.targetActive x.anchor x.path A B p i δ → Q i x
  have hh (i : Fin (n+1)) : ∃ W ∈ l,∃ δ>0,∀ᶠ x in (P.pool L B bg y d),x.anchor ∈ W → R i δ x := by
    obtain ⟨δ,hδ,h⟩ := (eventually_mem_nhdsWithin.and (h i)).exists
    have he : ∀ᶠ x in (P.joint L B bg y d),R i δ x := eventually_inf_principal.mp h
    obtain ⟨s,hs,t,ht,he⟩ := mem_inf_iff.mp he
    obtain ⟨W,hW,hu⟩ := mem_comap.mp ht
    refine ⟨W,hW,δ,hδ,?_⟩
    refine Filter.Eventually.mono (show ∀ᶠ x in (P.pool L B bg y d),x ∈ s from @hs) ?_
    intro x hx hw
    change x ∈ {x | R i δ x}
    rw [he];exact ⟨hx,hu hw⟩
  choose W hW δ hδ hr using hh
  refine ⟨{a | ∀ i,a ∈ W i},eventually_all.mpr hW,fun i => ⟨δ i,hδ i,?_⟩⟩
  intro β m T φ ht ha
  apply eventually_inf_principal.mpr
  filter_upwards [ht.pooled.eventually (hr i),ha] with x hx ha
  exact hx (ha i)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfilePins
section -- module Hilbert16.Flags.ProfileRetain
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
variable {w : Point n (ι→ℂ)} {r R : ℝ}
theorem Capture.retain (h : P.Capture L bg q u r)
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (ho : w.2-u.2 ∈ P.offsets)
    (hr : R+‖w.2-u.2‖ ≤ r) (hh : ‖(P.restore L bg q) u-w.2‖ < R) :
    (P.restore L bg q) w = (P.restore L bg q) u ∧ P.Capture L bg q w R := by
  let g := fun x => x+(u-w)
  have hw : g w = u := by simp [g]
  have hc : Continuous g := continuous_id.add continuous_const
  have ht : Tendsto g (𝓝 w) (𝓝 u) := by rw [←hw];exact hc.continuousAt
  have hf (x : (Point n (ι → ℂ))) (j) (hj : ¬L.dep j) : (g x).1 j = x.1 j := by
    change x.1 j + (u.1 j - w.1 j) = _
    rw [he j hj,sub_self,add_zero]
  have hm (x : (Point n (ι → ℂ))) : x.2-(g x).2 = w.2-u.2 := by change x.2-(x.2+(u.2-w.2)) = _;abel
  have hv (x : (Point n (ι → ℂ))) : x.2-(g x).2 ∈ P.offsets := (hm x).symm ▸ ho
  have hu (x : (Point n (ι → ℂ))) : (g x).2-x.2 ∈ P.offsets := by
    simpa using offset_sub (P.offset_zero) (hv x)
  have ha : ∀ᶠ x in 𝓝 w,P.Root L bg q x ((P.restore L bg q) (g x)) :=
    (ht.eventually h.near).mono fun x h => h.relocate (hf x) (hv x)
  have hb : ∀ᶠ x in 𝓝 w,∀ b,‖b-x.2‖ ≤ R → P.Root L bg q x b → b = (P.restore L bg q) (g x) := by
    filter_upwards [ht.eventually h.unique] with x hx b hb hd
    apply hx _ _ (hd.relocate (fun j hj => (hf x j hj).symm) (hu x))
    have he := dist_triangle b x.2 (g x).2
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,hm] at he
    exact he.trans ((add_le_add_left hb _).trans hr)
  have hx := capture_of_bound (h.continuous.comp_of_eq hc.continuousAt hw)
    (by simpa only [comp_apply,hw] using hh) ha hb
  exact ⟨hx.1.eq_of_nhds.trans (congrArg _ hw),hx.2⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileRetain
section -- module Hilbert16.Flags.ProfileChain
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
variable {d w : ℂ} {r e : ℝ}
public def SafeShift (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (i : Fin (n+1))
    (v : ((ι → ℂ))) (u : (Point n (ι → ℂ))) (r e : ℝ) (d : ℂ) :=
  let a := shift v (lowerPoint i u) d
  P.Capture L bg (i.val+1) a r ∧ ‖P.restore L bg (i.val+1) a - a.2‖ ≤ e
theorem SafeShift.change (hd : P.SafeShift L bg i v u r e d)
    (hw : P.SafeShift L bg i v u r e (d+w)) (he : 4*e ≤ r) :
    P.arc L bg i v (((P.arc L bg i v u)) d) w = ((P.arc L bg i v u)) (d+w) ∧
      P.Capture L bg (i.val+1) (shift v (lowerPoint i (((P.arc L bg i v u)) d)) w) (3*e) := by
  let a := ((shift v (lowerPoint i u))) (d+w)
  let b := shift v (lowerPoint i (((P.arc L bg i v u)) d)) w
  have hp : ∀ j,¬L.dep j → (((P.arc L bg i v u)) d).1 j = u.1 j := fun j hj => L.regenerated_free bg hj _
  have hf : ∀ j,¬L.dep j → a.1 j = b.1 j := fun j hj => arc_free u d j hj
  have hb : b.2-a.2 = (P.restore L bg (i.val+1)) (((shift v (lowerPoint i u))) d) - (((shift v (lowerPoint i u))) d).2 := by
    change (P.restore L bg (i.val+1)) (((shift v (lowerPoint i u))) d) + w • v - (u.2+(d+w) • v) = (P.restore L bg (i.val+1)) (((shift v (lowerPoint i u))) d) - (u.2+d • v)
    rw [add_smul];abel
  have ho : b.2-a.2 ∈ P.offsets := hb.symm ▸ hd.1.here.1
  have hn : ‖b.2-a.2‖ ≤ e := by rw [hb];exact hd.2
  have hz : (P.restore L bg (i.val+1)) b = (P.restore L bg (i.val+1)) a ∧ P.Capture L bg (i.val+1) b (3*e) := by
    by_cases h0 : 0 < e
    · apply hw.1.retain hf ho (by linarith)
      have h := dist_triangle ((P.restore L bg (i.val+1)) a) a.2 b.2
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev a.2 b.2] at h
      have hw' : ‖(P.restore L bg (i.val+1)) a-a.2‖ ≤ e := hw.2
      linarith
    have hh : SameInput L a b := ⟨(sub_eq_zero.mp (norm_le_zero_iff.mp (hn.trans (le_of_not_gt h0)))).symm,hf⟩
    have hc := hh.capture hw.1
    refine ⟨hh.restore.symm,hc.continuous,hc.near,?_⟩
    filter_upwards [hc.unique] with x hx k hk
    exact hx k (hk.trans (by linarith [norm_nonneg (b.2-a.2)]))
  refine ⟨?_,hz.2⟩
  change point L bg (((P.arc L bg i v u)) d) ((P.restore L bg (i.val+1)) b) = point L bg u ((P.restore L bg (i.val+1)) a)
  rw [hz.1,point_eq hp]
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileChain
section -- module Hilbert16.Flags.Variations.Secant
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Spectrum Implicit
variable {κ : Type} {l : Filter κ} {Z : κ → ℂ} {s : κ → ℂ} {a b c : ℝ}
    {f g j : κ → ℝ → ℂ}
public structure Step (l : Filter κ) (Z s : κ → ℂ) (f g : κ → ℝ → ℂ) : Prop where
  smooth : ∀ᶠ x in zone l,DifferentiableAt ℝ (f x.1) x.2
  defect : ∀ a,StripRate l (Complex.re ∘ Z) a (fun i t => deriv (f i) t - s i*g i t)
variable (h : Step l Z s f g) (hz : Tendsto (Complex.re ∘ Z) l atTop) (hs : Rate l (Complex.re ∘ Z) a s)
include h hz hs in
theorem Step.move (hg : StripRate l ((Complex.re ∘ Z)) b g) :
    StripRate l ((Complex.re ∘ Z)) (a+b) (fun i t => f i t - f i 0) := by
  have hh : StripRate l ((Complex.re ∘ Z)) (a+b) (fun i => deriv (f i)) :=
    ((h.defect (a+b)).add (hg.mul_left hs) (hz.comp tendsto_fst)).congr
      (.of_forall fun _ => sub_add_cancel _ _)
  exact hh.primitive (h.smooth.mono fun x hx => hx.hasDerivAt.sub_const _) (.of_forall fun _ => sub_self _)
include h hz hs in
theorem Step.error (k : Step l Z s g j) (hj : StripRate l ((Complex.re ∘ Z)) b j) :
    Rate l ((Complex.re ∘ Z)) (2*a+b) (fun i => f i 1 - f i 0 - s i*g i 0) := by
  have hg := (k.move hz hs hj).mul_left hs
  rw [show a+(a+b) = 2*a+b by ring] at hg
  let e := fun i (t : ℝ) => f i t - f i 0 - t • (s i*g i 0)
  have hh : StripRate l ((Complex.re ∘ Z)) (2*a+b) (fun i t => deriv (f i) t - s i*g i 0) := by
    apply ((h.defect (2*a+b)).add hg (hz.comp tendsto_fst)).congr
    exact .of_forall fun _ => by dsimp only [uncurry];ring
  have he : StripRate l ((Complex.re ∘ Z)) (2*a+b) e := by
    refine hh.primitive ?_ (.of_forall fun _ => by simp [e])
    filter_upwards [h.smooth] with x hx
    have hv := (hasDerivAt_id x.2).smul_const (s x.1*g x.1 0)
    rw [one_smul] at hv
    exact (hx.hasDerivAt.sub_const _).sub hv
  simpa only [e,one_smul] using he.endpoint (show (1:ℝ) ∈ Icc 0 1 by simp)
include h hz hs in
theorem Step.secant (k : Step l Z s g j)
    (hf : StripRate l ((Complex.re ∘ Z)) b f) (hg : StripRate l ((Complex.re ∘ Z)) b g) (hj : StripRate l ((Complex.re ∘ Z)) b j) :
    (valueGrade hz).Secant a b s (fun i => f i 0) (fun i => g i 0) (fun i => f i 1) :=
  ⟨hf.endpoint (t:=0) (by simp),hg.endpoint (t:=0) (by simp),h.error hz hs k hj⟩
include h hz hs in
theorem Step.pivot (k : Step l Z s g j) (hb : b ≤ 0)
    (hg : Rate l ((Complex.re ∘ Z)) 0 (fun i => g i 0)) (hj : StripRate l ((Complex.re ∘ Z)) b j) :
    (valueGrade hz).Secant (a+b) 0 s 0 (fun i => g i 0) (fun i => f i 1 - f i 0) := by
  refine ⟨Rate.zero (.of_forall fun _ => rfl),hg,?_⟩
  rw [sub_zero]
  exact (h.error hz hs k hj).weaken (show 2*(a+b)+0 ≤ 2*a+b by linarith)
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.Variations.Secant
section -- module Hilbert16.Flags.Variations.Chord
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {κ X : Type} {l : Filter κ} {m : Filter (κ × ℂ)} {Z c s : κ → ℂ}
  {γ : κ → ℂ → X} {F G : X → ℂ} {a b : ℝ}
public def insertChord (c s : κ → ℂ) (x : κ × ℝ) := (x.1,chord c s x.1 x.2)
public def pathChord (γ : κ → ℂ → X) (c s : κ → ℂ) (i : κ) := γ i ∘ chord c s i
theorem chord_discs {r : κ → ℝ} (h : ∀ᶠ i in l,‖c i‖ ≤ r i ∧ ‖c i+s i‖ ≤ r i) :
    Tendsto (insertChord c s) (zone l) (discs l r) := by
  intro S hS
  apply eventually_prod_principal_iff.mpr
  filter_upwards [h,discs.every.mp hS] with i hi hs t ht
  apply hs
  have he : chord c s i t = (1-t) • c i + t • (c i+s i) := by
    unfold chord;module
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  linarith [mul_le_mul_of_nonneg_left hi.1 (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hi.2 ht.1]
public structure DiscStep (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X) (F G : X → ℂ) : Prop where
  smooth : ∀ᶠ x in m,DifferentiableAt ℝ (F ∘ γ x.1) x.2
  defect : ∀ d ∈ ({1,Complex.I} : Set ℂ),∀ a,Rate m (Complex.re ∘ Z ∘ Prod.fst) a
    (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - d*G (uncurry γ x))
variable (ht : Tendsto (insertChord c s) (zone l) m)
include ht
theorem chord_bound (h : Rate m (((Complex.re ∘ Z)) ∘ Prod.fst) b (F ∘ uncurry γ)) :
    StripRate l ((Complex.re ∘ Z)) b (fun x => F ∘ pathChord γ c s x) := fun t hv => ht.eventually (h t hv)
theorem DiscStep.step (h : DiscStep m Z γ F G) (hz : Tendsto ((Complex.re ∘ Z)) l atTop) (hs : Rate l ((Complex.re ∘ Z)) b s) :
    Step l Z s (fun x => F ∘ pathChord γ c s x) (fun x => G ∘ pathChord γ c s x) := by
  let A := fun x : κ × ℝ => fderiv ℝ (F ∘ γ x.1) (chord c s x.1 x.2)
  let g := G ∘ uncurry (pathChord γ c s)
  have hd : ∀ᶠ x in zone l,HasDerivAt (F ∘ pathChord γ c s x.1) (A x (s x.1)) x.2 := by
    filter_upwards [ht.eventually h.smooth] with x hx
    have he := ((hasDerivAt_id' x.2).smul_const (s x.1)).const_add (c x.1)
    rw [one_smul] at he
    change DifferentiableAt ℝ (F ∘ γ x.1) (chord c s x.1 x.2) at hx
    exact hx.hasFDerivAt.comp_hasDerivAt x.2 he
  refine ⟨hd.mono fun _ h => h.differentiableAt,fun a => ?_⟩
  have hr (d) (hm : d ∈ ({1,Complex.I} : Set ℂ)) (u : ℂ → ℝ) (hu : ∀ z,|u z| ≤ ‖z‖) :
      Rate (zone l) (((Complex.re ∘ Z)) ∘ Prod.fst) a (fun x => u (s x.1) • (A x d - d*g x)) := by
    have he : Rate (zone l) (((Complex.re ∘ Z)) ∘ Prod.fst) (a-b) (fun x => A x d - d*g x) :=
      fun t hv => ht.eventually (h.defect d hm (a-b) t hv)
    have hb : Rate (zone l) (((Complex.re ∘ Z)) ∘ Prod.fst) b (s ∘ Prod.fst) :=
      fun t hv => tendsto_fst.eventually (hs t hv)
    rw [← show b+(a-b) = a by ring]
    exact hb.product he (.of_forall fun _ => by rw [norm_smul,Real.norm_eq_abs];gcongr;apply hu)
  apply ((hr 1 (by simp) _ Complex.abs_re_le_norm).add
    (hr Complex.I (by simp) _ Complex.abs_im_le_norm) (hz.comp tendsto_fst)).congr
  filter_upwards [hd] with x hx
  change _ = deriv (F ∘ pathChord γ c s x.1) x.2 - s x.1*g x
  rw [hx.deriv]
  let z := s x.1
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul,Complex.re_add_im]
  change _ = A x z - z*g x
  conv_rhs => rw [he,map_add,map_smul,map_smul]
  simp only [Complex.real_smul,z]
  ring
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.Variations.Chord
section -- module Hilbert16.Flags.Variations.Actions
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit Spectrum
variable {κ X : Type} {l : Filter κ} {m : Filter (κ × ℂ)} {Z c s : κ → ℂ}
  {γ : κ → ℂ → X} {F G : X → ℂ} {a b : ℝ} {v : (X → ℂ) → X → ℂ}
  {S : Set (X → ℂ)}
public def OnDisc (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X) (b : ℝ) (F : X → ℂ) :=
  Rate m (Complex.re ∘ Z ∘ Prod.fst) b (F ∘ uncurry γ)
public structure DiscActions (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X)
    (v : (X → ℂ) → X → ℂ) (S : Set (X → ℂ)) : Prop where
  stable : ∀ f ∈ S,v f ∈ S
  step : ∀ f ∈ S,DiscStep m Z γ f (v f)
  priced : ∀ f ∈ S,∃ b,OnDisc m Z γ b f
namespace DiscActions
variable (h : DiscActions m Z γ v S) (hf : F ∈ S)
public def Minorant (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X)
    (v : (X → ℂ) → X → ℂ) (F : X → ℂ) (b : ℝ) :=
  OnDisc m Z γ b F ∧ OnDisc m Z γ b (v F) ∧ OnDisc m Z γ b (v (v F))
theorem Minorant.weaken (h : Minorant m Z γ v F b) (ha : a ≤ b) : Minorant m Z γ v F a :=
  ⟨h.1.weaken ha,h.2.1.weaken ha,h.2.2.weaken ha⟩
include h hf
lemma minorant : ∃ b ≤ 0,Minorant m Z γ v F b := by
  obtain ⟨a,ha⟩ := h.priced _ hf
  obtain ⟨b,hb⟩ := h.priced _ (h.stable _ hf)
  obtain ⟨c,hc⟩ := h.priced _ (h.stable _ (h.stable _ hf))
  refine ⟨min (min 0 a) (min b c),(min_le_left ..).trans (min_le_left ..),?_,?_,?_⟩
  · exact ha.weaken ((min_le_left ..).trans (min_le_right ..))
  · exact hb.weaken ((min_le_right ..).trans (min_le_left ..))
  exact hc.weaken ((min_le_right ..).trans (min_le_right ..))
lemma minorant_zero (hb : ∀ f ∈ S,OnDisc m Z γ 0 f) : Minorant m Z γ v F 0 :=
  ⟨hb _ hf,hb _ (h.stable _ hf),hb _ (h.stable _ (h.stable _ hf))⟩
theorem secant (hb : Minorant m Z γ v F b)
    (ht : Tendsto (insertChord c s) (zone l) m) (hz : Tendsto ((Complex.re ∘ Z)) l atTop) (hs : Rate l ((Complex.re ∘ Z)) a s) :
    (valueGrade hz).Secant a b s (fun x => F (γ x (c x))) (fun x => v F (γ x (c x)))
      (fun x => F (γ x (c x+s x))) := by
  have hd := ((h.step _ hf).step ht hz hs).secant hz hs ((h.step _ (h.stable _ hf)).step ht hz hs)
    (chord_bound ht hb.1) (chord_bound ht hb.2.1) (chord_bound ht hb.2.2)
  simpa only [comp_apply,pathChord,chord,zero_smul,add_zero,one_smul] using hd
end DiscActions
end Hilbert16.Flags.TrialSegment
end
end -- module Hilbert16.Flags.Variations.Actions
section -- module Hilbert16.Flags.Variations.Trial
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit Transfer Spectrum TrialSegment
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y (q+1)} {J : Set Y} {P : Panels n Y}
    {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {p : Junction n Y}
namespace Panels
public def trialRing (P : Panels n Y) (J : Set Y) : ℕ → Subring (Point n Y → ℂ)
  | 0 => P.ring J 0
  | k+1 => P.fields (k+1)
theorem ring_le_trialRing : P.ring J q ≤ P.trialRing J q := by
  cases q with
  | zero => exact le_rfl
  | succ q => rintro F ⟨D,hD,rfl⟩;exact hD.root
public def DiscTrial (P : Panels n Y) (J : Set Y) (q : ℕ)
    (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) (p : Junction n Y)
    (m : Filter (p.ι × ℂ)) (γ : p.ι → ℂ → (Point n Y)) :=
  DiscActions m p.phase γ (v q) (P.trialRing J q) ∧
    ∀ f ∈ P.trialRing J q,OnDisc m p.phase γ 0 f
variable {m : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → Point n Y}
    {c s : p.ι → ℂ} {b : ℝ}
public def DiscTrial.segment (h : P.DiscTrial J q v p m γ) (ht : Tendsto (insertChord c s) (zone p.l) m)
    (hs : Rate p.l ((Complex.re ∘ p.phase)) b s) (hi : (fun x => γ x (c x)) =ᶠ[p.l] p.after)
    (ho : {p with after := fun x => γ x (c x+s x)} ∈ P.casesAt q) :
    P.Trial J q v p where
  path := pathChord γ c s
  distance := s
  old := by simpa only [pathChord,comp_apply,chord,one_smul] using ho
  initial := by simpa only [pathChord,comp_apply,chord,zero_smul,add_zero] using hi
  smooth := fun f hf => ((h.1.step f (ring_le_trialRing hf)).step ht p.large hs).smooth
  slow := fun f hf => chord_bound ht (h.2 f (ring_le_trialRing hf))
  defect := fun f hf => ((h.1.step f (ring_le_trialRing hf)).step ht p.large hs).defect
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Variations.Trial
section -- module Hilbert16.Flags.PanelCompletion
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable (P : Panels n Y) (J)
public def closure : Panels n Y where
  casesAt k := {j | ∀ D : Tree n Y (k+1),P.Fits J D → j.crosses D}
  fields := P.fields
  scalar := P.scalar
variable {P J} {j k : Junction n Y}
theorem closure_refines (hk : k ∈ P.casesAt q) (hj : j.Refines k) : j ∈ (P.closure J).casesAt q :=
  fun _ hd => hj.crosses (hd.checked.2.1 k hk)
theorem Fits.closure (h : P.Fits J D) : (P.closure J).Fits J D := by
  induction q with
  | zero => exact ⟨h.legal,h.checked⟩
  | succ q ih =>
    exact ⟨h.legal,h.root,fun _ hj => hj D h,fun t => (ih (h.next t)).checked⟩
theorem Fits.unclose (h : (P.closure J).Fits J D) : P.Fits J D := by
  induction q with
  | zero => exact ⟨h.legal,h.checked⟩
  | succ q ih =>
    exact ⟨h.legal,h.root,fun j hj => h.checked.2.1 j (closure_refines hj (.refl j)),fun t => (ih (h.next t)).checked⟩
theorem closure_ring : (P.closure J).ring J q = P.ring J q := by
  ext G
  exact ⟨fun ⟨U,hU,h⟩ => ⟨U,hU.unclose,h⟩,fun ⟨U,hU,h⟩ => ⟨U,hU.closure,h⟩⟩
theorem closure_trialRing : (P.closure J).trialRing J q = P.trialRing J q := by
  cases q with
  | zero => exact closure_ring
  | succ _ => rfl
theorem Differentiates.closure {v : ℕ → ((Point n Y)→ℂ) → ((Point n Y)→ℂ)} {u : (Y→ℂ) → (Y→ℂ)}
    (h : P.Differentiates J v u q) : (P.closure J).Differentiates J v u q := by
  intro D hD
  obtain ⟨E,hE,he⟩ := h _ hD.unclose
  exact ⟨E,hE.closure,he⟩
theorem DiscTrial.closure {v : ℕ → ((Point n Y)→ℂ) → ((Point n Y)→ℂ)} {e : Filter (j.ι × ℂ)} {γ : j.ι → ℂ → (Point n Y)}
    (h : P.DiscTrial J q v j e γ) : (P.closure J).DiscTrial J q v j e γ := by
  unfold DiscTrial;rw [closure_trialRing];exact h
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PanelCompletion
section -- module Hilbert16.Flags.Variations.Prepared
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Implicit Transfer Complexify Response TrialSegment
open scoped Classical
variable {α ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n q : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {y : ι → ℝ} {C : L.Register bg y} {J : Set (ι → ℂ)} {T : GraphTangent n ι}
    {p : Junction n (ι → ℂ)} {l : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → Point n (ι → ℂ)}
    {place : p.ι × ℂ → ℂ} {H : Site L i (uncurry γ) place l} {F : Point n (ι → ℂ) → ℂ}
namespace GraphTangent
public def OnDisc (T : GraphTangent n ι) (C : L.Register bg y) (p : Junction n ((ι → ℂ)))
    {l : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → (Point n (ι → ℂ))} {place : p.ι × ℂ → ℂ}
    (H : Site L i (uncurry γ) place l) : Prop :=
  (∀ d ∈ ({1,Complex.I} : Set ℂ),Following H bg (lift y) (p.phase ∘ Prod.fst) (fun _ => d) T d) ∧
  ∀ F ∈ C.panel.fields (i.val+1),∃ S,samples L i (uncurry γ) place bg F S l
theorem OnDisc.actions (h : T.OnDisc C p H) (ht : T.Regular L bg C J) :
    DiscActions l p.phase γ (T.sense L bg (i.val+1)) (C.panel.fields (i.val+1)) := by
  have hv := h.1 1 (by simp)
  refine ⟨fun F hF => stable (fun k => Panels.uncharged_fields _ _ _ (ht.2 _ i.is_le k)) hF,?_,?_⟩
  · intro F hF
    obtain ⟨S,hs⟩ := h.2 F hF
    exact ⟨hv.smooth hs,fun d hd a => (h.1 d hd).defect hs a⟩
  intro F hF
  obtain ⟨S,hs⟩ := h.2 F hF
  obtain ⟨b,_,hb⟩ := growth_rate hv.large (hv.grows hs)
  exact ⟨b,hb⟩
theorem OnDisc.trial (h : T.OnDisc C p H) (ht : T.Regular L bg C J)
    (hc : CostsLess l H.masks.V (Complex.re ∘ (p.phase ∘ Prod.fst))) :
    C.panel.DiscTrial J (i.val+1) (T.sense L bg) p l γ := by
  refine ⟨h.actions ht,?_⟩
  intro F hF
  obtain ⟨S,hs⟩ := h.2 F hF
  exact (h.1 1 (by simp)).slow hs hc
theorem tip_trial (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),TipFollowing l γ (lift y) (fun _ => d) T d)
    (ht : AnalyticOnNhd ℂ T.tip J) (hy : lift y ∈ J) (hl : Tendsto Prod.fst l p.l) :
    C.panel.DiscTrial J 0 (T.sense L bg) p l γ := by
  have hv := h 1 (by simp)
  have hs : ∀ F ∈ C.panel.trialRing J 0,TrialSegment.OnDisc l p.phase γ 0 F := by
    rintro _ ⟨D,hD,rfl⟩
    exact hv.slow hy hD.legal (p.large.comp hl)
  refine ⟨⟨fun _ hF => (terminal ht).ring hF,?_,fun _ hF => ⟨0,hs _ hF⟩⟩,hs⟩
  rintro _ ⟨D,hD,rfl⟩
  refine ⟨(hv.derivative (L:=L) (bg:=bg) hy hD.legal).mono fun _ h => h.1,?_⟩
  intro d hd a
  exact Rate.zero (((h d hd).derivative (L:=L) (bg:=bg) hy hD.legal).mono fun _ h => sub_eq_zero.mpr h.2)
end GraphTangent
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.Prepared
section -- module Hilbert16.Flags.Variations.TipArc
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
public def tipArc (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (v : ((ι → ℂ))) (x : (Point n (ι → ℂ))) (t : ℂ) : (Point n (ι → ℂ)) := point L bg x (P.restore L bg 0 (shift v x t))
theorem tipArc_zero (h : P.OrdinaryReady y) (x : (Point n (ι → ℂ))) (hb : L.Balanced bg x)
    (hs : P.solves 0 x) : P.tipArc L bg v x 0 = x := by
  have hr : P.Root L bg 0 x x.2 := ⟨by rw [sub_self];apply offset_zero,(h.same (x:=point L bg x x.2) (x':=x) rfl).mpr hs⟩
  have he : P.restore L bg 0 x = x.2 := hr.restore_eq fun w hw _ => by
    rw [sub_self,norm_zero] at hw; exact sub_eq_zero.mp (norm_eq_zero.mp (hw.antisymm (norm_nonneg _)))
  rw [tipArc,show shift v x 0 = x by simp [shift],he];exact hb.fixed
theorem OrdinaryReady.tipArc_snd (h : P.OrdinaryReady y) (x : (Point n (ι → ℂ))) (t : ℂ) :
    (P.tipArc L bg v x t).2 = P.ordinary L bg (x.2+t • v) := h.restore_eq _
variable {κ : Type} {m : Filter (κ × ℂ)} {z : κ → Point n (ι → ℂ)}
variable (h : P.OrdinaryReady y) (ht : Tendsto (fun a : κ × ℂ => (z a.1).2 + a.2 • v) m (𝓝 y))
include h ht
theorem OrdinaryReady.arc_base : Tendsto (fun x => (uncurry ((fun r => tipArc P L bg v (z r))) x).2) m (𝓝 y) := by
  have ha := (h.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp ht
  rw [h.value] at ha
  exact ha.congr' (.of_forall fun x => (h.tipArc_snd ..).symm)
theorem OrdinaryReady.arc_smooth : Sliding L 0 bg m ((fun r => tipArc P L bg v (z r))) := by
  refine ⟨.of_forall fun x => .of_forall fun t => ⟨L.rebuild_balanced bg _,fun j _ hj => ?_⟩,?_⟩
  · change L.regenerated bg j _ = L.regenerated bg j _
    rw [L.regenerated_free bg hj,L.regenerated_free bg hj]
  filter_upwards [ht.eventually (h.analytic (L:=L) (bg:=bg)).eventually_analyticAt] with x hx
  have he : Prod.snd ∘ P.tipArc L bg v (z x.1) =
      P.ordinary L bg ∘ (fun t => (z x.1).2+t • v) := funext fun t => h.tipArc_snd _ t
  rw [he]
  exact (hx.comp (f:=fun t : ℂ => (z x.1).2+t • v) (by fun_prop)).restrictScalars.differentiableAt
theorem OrdinaryReady.arc_roots :
    ∀ᶠ x in m,∀ᶠ t in 𝓝 x.2,P.Root L bg 0 (shift v (z x.1) t) (P.tipArc L bg v (z x.1) t).2 := by
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (h.near (L:=L) (bg:=bg)))] with x hx
  have hc : ContinuousAt (fun t : ℂ => (z x.1).2+t • v) x.2 := by fun_prop
  filter_upwards [hc.eventually hx] with t ht
  rw [h.tipArc_snd,h.root_iff];exact ht
theorem OrdinaryReady.tip (d : ℂ) : TipFollowing m ((fun r => tipArc P L bg v (z r))) y (fun _ => d) (P.motion L bg v) d := by
  have hg := h.arc_smooth (L:=L) (bg:=bg) ht
  have hr := h.arc_roots (L:=L) (bg:=bg) ht
  apply h.follows hg (h.arc_base ht) (hr.mono fun _ hx => hx.mono fun _ ht => ht.2)
  refine ((velocity_offset (P:=P) (v:=v) hg.smooth ?_).mono fun _ h => h d)
  filter_upwards [hr] with x hx
  refine ⟨(z x.1).2,0,hx.mono fun t h => ?_⟩
  rw [sub_zero];exact h.1
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.TipArc
section -- module Hilbert16.Flags.Variations.TipGradient
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × ℂ)} {U : κ × ℂ → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → ℂ → Point n (ι → ℂ)}
    {place : κ × ℂ → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
variable {T : GraphTangent n ι} {c : ℂ} {J : Set (ι → ℂ)} {D : Tree n (ι → ℂ) 0}
theorem TipFollowing.gradient_eq
    (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),TipFollowing l γ y (fun _ => d) T d)
    (hy : y ∈ J) (hD : D.Legal J) :
    ∀ᶠ x in l,fderiv ℝ (D.root ∘ γ x.1) x.2 = DiscEstimate.gradient (T.sense L bg 0 D.root (uncurry γ x)) := by
  filter_upwards [(h 1 (by simp)).derivative (L:=L) (bg:=bg) hy hD,
    (h Complex.I (by simp)).derivative (L:=L) (bg:=bg) hy hD] with x h₁ h₂
  rw [real_columns (fderiv ℝ _ _),real_columns (DiscEstimate.gradient _),h₁.2,h₂.2]
  simp only [DiscEstimate.gradient,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
    mul_one,one_mul,mul_comm _ Complex.I]
theorem TipFollowing.gradient
    (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),TipFollowing l γ y (fun _ => d) T d)
    (hy : y ∈ J) (hD : D.Legal J)
    (ht : Tendsto (T.sense L bg 0 D.root ∘ uncurry γ) l (𝓝 c)) :
    Tendsto (fun x => fderiv ℝ (D.root ∘ γ x.1) x.2) l (𝓝 (DiscEstimate.gradient c)) :=
  (ht.smul_const (ContinuousLinearMap.id ℝ ℂ)).congr'
    ((TipFollowing.gradient_eq (L:=L) (bg:=bg) h hy hD).mono fun _ h => h.symm)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.TipGradient
section -- module Hilbert16.Flags.Variations.TipTrial
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
theorem tip_slope (T : GraphTangent n ι) (hc : D.Clean) (x : (Point n (ι → ℂ))) :
    T.sense L bg 0 (D.centralBranch 0).root x = T.partialTip D x.2 := by
  have he : (fun t => (D.centralBranch 0).root (x.1,t)) = D.centerValue :=
    funext fun _ => zero_branch_eq hc _
  simp only [GraphTangent.sense,he,partialTip]
variable {κ : Type} {m : Filter (κ × ℂ)} {z : κ → Point n (ι → ℂ)}
    (h : P.OrdinaryReady y)
    (ht : Tendsto (fun a : κ × ℂ => (z a.1).2 + a.2 • v) m (𝓝 y))
    (hc : D.Clean) (hd : AnalyticAt ℂ D.centerValue y)
include h ht hc hd in
theorem OrdinaryReady.tip_slope :
    Tendsto (((motion L bg P v)).sense L bg 0 ((Tree.root (D.centralBranch 0))) ∘ uncurry ((fun r => tipArc P L bg v (z r)))) m (𝓝 (((motion L bg P v)).partialTip D y)) := by
  have hs : AnalyticAt ℂ (((motion L bg P v)).partialTip D) y :=
    ((hd.fderiv.contDiffAt (n:=⊤)).clm_apply (h.tip_analytic v).contDiffAt).analyticAt
  exact (hs.continuousAt.tendsto.comp (h.arc_base ht)).congr' (.of_forall fun _ => (Profile.tip_slope _ hc _).symm)
include h ht hc hd in
theorem OrdinaryReady.tip_gradient :
    Tendsto (fun a => fderiv ℝ (((Tree.root (D.centralBranch 0))) ∘ P.tipArc L bg v (z a.1)) a.2) m
      (𝓝 (DiscEstimate.gradient (((motion L bg P v)).partialTip D y))) := by
  have he : (D.centralBranch 0).Legal {y} := by
    have hk := hc.branch (k:=0) (Nat.zero_le _)
    have ha := D.centralBranch_value (k:=0) (Nat.zero_le _)
    generalize D.centralBranch 0 = V at hk ha ⊢
    cases V with
    | pair F =>
      change F false = F true at hk
      change F true = D.centerValue at ha
      rintro (_|_) _ rfl
      · rw [hk,ha]; exact hd
      · rw [ha]; exact hd
  exact TipFollowing.gradient (fun d _ => h.tip ht d) (mem_singleton _) he (h.tip_slope ht hc hd)
variable {a : ι → ℝ} {J : Set (ι → ℂ)} {C : L.Register bg a}
    {p : Junction n (ι → ℂ)} {z' : p.ι → Point n (ι → ℂ)} {m' : Filter (p.ι × ℂ)}
theorem OrdinaryReady.tip_trial (h : P.OrdinaryReady (Complexify.lift a))
    (hu : Tendsto (fun x : p.ι × ℂ => (z' x.1).2+x.2 • v) m' (𝓝 (Complexify.lift a)))
    (hv : P.valid L bg C J) (hy : Complexify.lift a ∈ J) (hl : Tendsto Prod.fst m' p.l) :
    C.panel.DiscTrial J 0 ((P.motion L bg v).sense L bg) p m' (fun r => P.tipArc L bg v (z' r)) :=
  GraphTangent.tip_trial (fun d _ => h.tip hu d) (hv.2 v).1 hy hl
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.TipTrial
section -- module Hilbert16.Flags.ProfileLink
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open TrialSegment Implicit
variable {F : (ι→ℂ) →L[ℂ] ℂ} {C : L.Register bg y} {J : Set (ι→ℂ)}
    {j : Junction n (ι→ℂ)} {e : Filter (j.ι × ℂ)}
public def stride (F : ((ι → ℂ)) →L[ℂ] ℂ) (a b : (Point n (ι → ℂ))) := F (a.2-b.2)
public def swing (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (i : Fin (n+1)) (v : ((ι → ℂ))) (a : (Point n (ι → ℂ))) : ℂ → (Point n (ι → ℂ)) :=
  if i=0 then P.tipArc L bg v a else P.arc L bg (prev i) v a
public def retie (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (i : Fin (n+1)) (v : ((ι → ℂ))) (F : ((ι → ℂ)) →L[ℂ] ℂ) (j : Junction n ((ι → ℂ))) : Junction n ((ι → ℂ)) :=
  { j with after := fun x => P.swing L bg i v (j.after x) (stride F (j.before x) (j.after x)) }
public def ChordTest (P : Profile n ι) (C : L.Register bg y) (J : Set ((ι → ℂ)))
    (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (F : ((ι → ℂ)) →L[ℂ] ℂ) (i : Fin (n+1)) (j : Junction n ((ι → ℂ))) :=
  let γ := fun x => P.swing L bg i v (j.after x)
  let d := fun x => stride F (j.before x) (j.after x)
  let T' := P.motion L bg v
  (fun x => γ x 0) =ᶠ[j.l] j.after ∧ ∃ m : Filter (j.ι × ℂ),Tendsto (insertChord 0 d) (zone j.l) m ∧
    C.panel.DiscTrial J i.val (T'.sense L bg) j m γ ∧
      Tendsto (T'.partialRow L bg D i.val ∘ uncurry γ) m (𝓝 (T'.partialTip D (lift y)))
theorem ChordTest.trial (ht : P.ChordTest C J v D F i j)
    (ha : P.retie L bg i v F j ∈ (C.panel.closure J).casesAt i.val)
    (hs : Rate j.l ((Complex.re ∘ j.phase)) 0 ((fun x => stride F (j.before x) (j.after x)))) (hc : (((P.motion L bg v))).partialTip D (lift y) ≠ 0)
    (hb : ∀ᶠ x in j.l,((fun q => Tree.root (D.centralBranch q))) (i.val+1) (j.before x) = 0 ∧ ((fun q => Tree.root (D.centralBranch q))) i.val (j.after x) = 0) :
    ∃ a : (C.panel.closure J).Trial J i.val ((((P.motion L bg v))).sense L bg) j,a.simple (D.centralBranch (i.val+1)) := by
  obtain ⟨hx,m,hj,hγ,hv⟩ := ht
  have he : {j with after := fun x => ((fun x => P.swing L bg i v (j.after x))) x ((0:j.ι → ℂ) x+((fun x => stride F (j.before x) (j.after x))) x)} ∈ (C.panel.closure J).casesAt i.val := by
    simp only [Pi.zero_apply,zero_add];exact ha
  refine ⟨hγ.closure.segment hj hs hx he,?_⟩
  unfold Panels.Trial.simple
  rw [D.centralBranch_next i.isLt]
  exact ⟨fun _ => Rate.zero (hb.mono fun _ h => h.1),fun _ => Rate.zero (hb.mono fun _ h => h.2),
    _,hc,hv.comp hj⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileLink
section -- module Hilbert16.Flags.ProfileGrid
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
public def Grid (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (v : ((ι → ℂ))) (i : Fin (n+1)) (u : (Point n (ι → ℂ))) (K : ℝ) :=
  ∃ r e,4*e ≤ r ∧ ∀ d,‖d‖ ≤ K → P.SafeShift L bg i v u r e d
theorem Grid.slide {K : ℝ} (h : P.Grid L bg v i u K) {a b : ℂ} (ha : ‖a‖ ≤ K) (hb : ‖a+b‖ ≤ K) :
    P.arc L bg i v (P.arc L bg i v u a) b = P.arc L bg i v u (a+b) ∧
      ∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (P.arc L bg i v u a)) b) r := by
  obtain ⟨r,e,he,h⟩ := h
  obtain ⟨hc,hd⟩ := (h a ha).change (h (a+b) hb) he
  exact ⟨hc,_,hd⟩
theorem accurate_shift {x : β × ℂ} (h : P.Accurate bg (T.sweep bg v ((T.heightPow) s)) i r k x) :
    P.SafeShift L bg i v ((proposed bg T) x.1) ((T.heightPow) r x.1) ((T.heightPow) k x.1) x.2 := by
  have ha := joint_shift (L:=L) (bg:=bg) (i:=i) (T.anchor x.1) (T.place x.1) (T.ord x.1) v x.2
  refine ⟨ha.capture h.1,?_⟩
  rw [proposed,←ha.restore];exact h.2
theorem Grid.of_accurate (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrk : r < k)
    (hr : ∀ᶠ x in ((discs e ((T.heightPow) s))),P.Accurate bg (T.sweep bg v ((T.heightPow) s)) i r k x) :
    ∀ᶠ x in e,P.Grid L bg v i ((proposed bg T) x) ((T.heightPow) s x) := by
  filter_upwards [discs.every.mp hr,height_take hh hrk 4] with x hx hr
  exact ⟨_,_,hr,fun w hw => accurate_shift (hx w hw)⟩
theorem stride_chosen (i j : Fin (n+1)) (x : β) :
    stride F (((regained (P.step v D) bg T)) i x) (((regained (P.step v D) bg T)) j x) = ((chosen (P.step v D) bg T F)) i x - ((chosen (P.step v D) bg T F)) j x := by
  unfold stride chosen
  rw [← map_sub,sub_sub_sub_cancel_right]
theorem Lifted.slide {x : β} (hi : P.Lifted bg T v D F i s x)
    (h : P.Grid L bg v i ((proposed bg T) x) ((T.heightPow) s x)) (w : ℂ) (hw : ‖((chosen (P.step v D) bg T F)) i x+w‖ ≤ (T.heightPow) s x) :
    P.arc L bg i v (((regained (P.step v D) bg T)) i x) w = ((fun i x => P.arc L bg i v ((proposed bg T) x))) i x (((chosen (P.step v D) bg T F)) i x+w) ∧
      ∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (((regained (P.step v D) bg T)) i x)) w) r := by
  have he := h.slide hi.1 hw
  rw [hi.2.1] at he
  exact he
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileGrid
section -- module Hilbert16.Flags.ProfilePulse
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
variable {j : Fin (n+1)} {a b : ℂ}
public def Pulse (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1))
    (F : ((ι → ℂ)) →L[ℂ] ℂ) (i : Fin (n+1)) (s : ℕ) (x : β) :=
  P.Lifted bg T v D F i s x ∧ P.Grid L bg v i (proposed bg T x) (T.heightPow s x)
theorem Pulse.motion {x : β} (hj : P.Pulse bg T v D F j s x) (ht : ‖((chosen (P.step v D) bg T F)) j x+a‖ ≤ (T.heightPow) s x) :
    P.arc L bg j v (((regained (P.step v D) bg T)) j x) a = P.regained bg ((T.sweep bg v ((T.heightPow) s))) j (x,((chosen (P.step v D) bg T F)) j x+a) ∧
      ∃ r,P.Capture L bg (j.val+1) (shift v (lowerPoint j (((regained (P.step v D) bg T)) j x)) a) r := by
  obtain ⟨he,hr⟩ := hj.1.slide hj.2 a ht
  exact ⟨he.trans (congrFun (regained_disc v ((T.heightPow) s)) (x,((chosen (P.step v D) bg T F)) j x+a)),hr⟩
theorem Pulse.initial {x : β} (hj : P.Pulse bg T v D F j s x) :
    P.arc L bg j v (((regained (P.step v D) bg T)) j x) 0 = ((regained (P.step v D) bg T)) j x := by
  have hm := hj.1.slide hj.2 0 (by simpa only [add_zero] using hj.1.1)
  rw [hm.1,add_zero]
  exact hj.1.2.1
theorem Pulse.endpoint {x : β} (hi : P.Pulse bg T v D F i s x) (hj : P.Pulse bg T v D F j s x) :
    ((regained (P.step v D) bg T)) i x = P.regained bg ((T.sweep bg v ((T.heightPow) s))) i (x,((chosen (P.step v D) bg T F)) i x) ∧
      P.arc L bg j v (((regained (P.step v D) bg T)) j x) (((fun x => stride F (((regained (P.step v D) bg T)) i x) (((regained (P.step v D) bg T)) j x))) x) = P.regained bg ((T.sweep bg v ((T.heightPow) s))) j (x,((chosen (P.step v D) bg T F)) i x) := by
  have he : ((chosen (P.step v D) bg T F)) j x + ((fun x => stride F (((regained (P.step v D) bg T)) i x) (((regained (P.step v D) bg T)) j x))) x = ((chosen (P.step v D) bg T F)) i x := by change ((chosen (P.step v D) bg T F)) j x + stride F (((regained (P.step v D) bg T)) i x) (((regained (P.step v D) bg T)) j x) = _;rw [stride_chosen];abel
  have hu := hj.motion (a:=((fun x => stride F (((regained (P.step v D) bg T)) i x) (((regained (P.step v D) bg T)) j x))) x) (by rw [he];exact hi.1.1)
  rw [he] at hu
  exact ⟨hi.1.2.1.symm.trans (congrFun (regained_disc v ((T.heightPow) s)) (x,((chosen (P.step v D) bg T F)) i x)),hu.1⟩
theorem Pulse.of_trial (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hrd : r < d) (hsd : s < d)
    (ha : ∀ᶠ x in e,(P.step v D).Accurate bg T i k d x)
    (hr : ∀ᶠ x in ((discs e ((T.heightPow) s))),P.Accurate bg ((T.sweep bg v ((T.heightPow) s))) i r (r+1) x) :
    ∀ᶠ x in e,P.Pulse bg T v D F i s x := by
  have hc := accurate_disc hr
  filter_upwards [ha,discs.every.mp hc,height_take hh hsd ‖F‖,height_take hh hrd (1+‖F‖*‖v‖),
    Grid.of_accurate hh (Nat.lt_succ_self r) hr] with x ha hc hu hv hg
  exact ⟨lift_at hF ha hc hu hv,hg⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfilePulse
section -- module Hilbert16.Flags.ProfilePulses
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {e : Filter β}
variable {F : (ι→ℂ) →L[ℂ] ℂ}
public def Pulses (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (B A p : ℝ) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (F : ((ι → ℂ)) →L[ℂ] ℂ) :=
  ∀ᶠ s : ℕ in atTop, ∃ d ≥ s,0 < s ∧
    ∀ {β : Type} {m : Filter β} (T : L.TargetFamily m B (Y:=ι→ℂ)) (φ : β → ℂ → ((ι → ℂ))),
      (P.step v D).Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ᶠ x in T.part A p i δ,P.Pulse bg T v D F i s x
variable [l.NeBot] (hc : L.FreezeContext M y bg)
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
include hc hF
theorem Restorable.pulses (ha : (P.step v D).Restorable L bg y A p k (fun _ => B))
    (hr : P.Restorable L bg y A (p+1) r (fun _ => B)) (hA : 0 ≤ A) (hp : 2 ≤ p) :
    P.Pulses L bg y B A p v D F := by
  obtain ⟨a,ha',hA'⟩ := hr (r+1)
  obtain ⟨w,hw⟩ := exists_nat_gt p
  filter_upwards [eventually_ge_atTop (a+w+r+1)] with s h₀
  have hps : p ≤ (s:ℝ) := hw.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨d,hd,hd'⟩ := ha (s+1)
  refine ⟨d+s,by omega,by omega,?_⟩
  intro β m T φ h i
  have ht := h.previous.lower (by omega : 0<s) (by omega)
  have hh := ht.disc (C:=1) (r:=T.heightPow s) (.of_forall fun _ => by rw [one_mul];exact le_rfl) v
  have h₁ := hA' (B:=0) _ _ (hh.lower ha' (by omega)) i
  obtain ⟨ε,hε,h₁⟩ := ((TestPath.small_parameters one_pos).and h₁).exists
  filter_upwards [ht.discs_le (i:=i) (v:=v) hc.analytic hc.symm hA hp hps hε.1,
    hd' (B:=0) T φ (h.lower hd (by omega)) i] with δ hδ hd
  exact Pulse.of_trial hF (ht.seed.height.mono_left part_le)
    (by omega : r < s+1) (by omega : s < s+1) hd (h₁.filter_mono hδ)
theorem prepared_pulses (h : Prepared P L bg y) (hr : Prepared (P.step v D) L bg y) (hp : 2 ≤ p) :
    ∀ᶠ A in atTop,P.Pulses L bg y B A p v D F := by
  filter_upwards [eventually_ge_atTop (0:ℝ),h B (p+1) (by linarith),hr B p hp] with A hA h hr
  exact Restorable.pulses hc hF hr.choose_spec.1 h.choose_spec.1 hA hp
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfilePulses
section -- module Hilbert16.Flags.ProfilePinning
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}
open Deck TargetFamily
variable {T : L.TargetFamily m B (Y:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
variable {r s : ℕ} {W : Set α} {F : (ι→ℂ) →L[ℂ] ℂ}
public def PinAccuracy (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (y : ι → ℝ)
    (B A p : ℝ) (d : ℕ) (W : Set α) (r k : ℕ) :=
  P.Pinned L bg y B A p d W (fun i => P.Accurate bg (P.universeSample L B bg y 0) i r k)
theorem Restorable.pins (h : P.Restorable L bg y A p r (fun _ => B)) (k : ℕ) :
    ∃ d > 0,∃ W ∈ l,P.PinAccuracy L bg y B A p d W r k := by
  obtain ⟨d,hd,h⟩ := h k
  refine ⟨d+1,by omega,pin_sample (d:=d) fun i => ?_⟩
  filter_upwards [h (B:=0) _ _ (universeSample_origin hd) i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx
theorem PinAccuracy.test (h : P.PinAccuracy L bg y B A p d W r k)
    (ht : P.Landing bg y T φ d) (ha : ∀ᶠ x in m,T.anchor x ∈ W) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,P.Accurate bg T i r k x := by
  filter_upwards [Pinned.test h ht ha i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx
public def PinPulse (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ) (y : ι → ℝ)
    (B A p : ℝ) (d : ℕ) (W : Set α) (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (F : ((ι → ℂ)) →L[ℂ] ℂ) (s : ℕ) :=
  (P.step v D).Pinned L bg y B A p d W (fun i => P.Pulse bg (P.universeSample L B bg y 0) v D F i s)
theorem Pulses.pins (h : P.Pulses L bg y B A p v D F) :
    ∀ᶠ s : ℕ in atTop,∃ d ≥ s,0<s ∧ ∃ W ∈ l,P.PinPulse L bg y B A p d W v D F s := by
  filter_upwards [h] with s h
  obtain ⟨d,hd,hs,h⟩ := h
  refine ⟨d+1,by omega,hs,pin_sample (d:=d) fun i => ?_⟩
  filter_upwards [h _ _ (universeSample_origin (hs.trans_le hd)) i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx
theorem PinPulse.test (h : P.PinPulse L bg y B A p d W v D F s)
    (ht : (P.step v D).Landing bg y T φ d) (ha : ∀ᶠ x in m,T.anchor x ∈ W) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,P.Pulse bg T v D F i s x := by
  filter_upwards [Pinned.test h ht ha i] with δ hi
  filter_upwards [hi] with x hx
  simpa only [Accurate,Pulse,Lifted,chosen,regained,proposed,heightPow,universeSample,frameAt] using hx
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfilePinning
section -- module Hilbert16.Flags.Intrinsic.ActiveLift
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Profile TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {M A B U p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {P : Profile n ι} {X : L.TargetFamily m B («Y»:=ι→ℂ)} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
  {F : (ι→ℂ)→L[ℂ]ℂ} {i : Fin (n+1)} {d k s : ℕ} {φ : β→ℂ→ι→ℂ} {W : Set α}
public def Profile.exposed (P : Profile n ι) (bg : Fin (n+1) → ((ι→ℂ)) → ℂ) (X : L.TargetFamily m B (Y:=((ι→ℂ))))
    (i : Fin (n+1)) (x : β) := (P.regained bg X i x,X.place x)
public def Sight.Follows (S : L.Sight bg y i) (P : Profile n ι) (X : L.TargetFamily m B (Y:=((ι→ℂ)))) (A p : ℝ) :=
  ∀ η>0,∀ᶠ δ in 𝓝[>] (0:ℝ),S.inputs δ ≤ map (P.exposed bg X i) (X.part A p i η)
variable {S : L.Sight bg y i}
lemma Sight.Follows.restrict (h : S.Follows P X A p) {Q : L.Sight bg y i}
    (he : ∀ᶠ η in 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),map (P.exposed bg X i) (X.part A p i δ) ≤ Q.inputs η) :
    S.Refines Q := by
  intro R hR
  obtain ⟨η,hη,hq⟩ := (he.and hR).exists
  obtain ⟨δ,hd,hδ⟩ := (eventually_mem_nhdsWithin.and hη).exists
  exact (h δ hd).mono fun _ he => ⟨η,hq,he.trans hδ⟩
theorem Sight.Follows.previous [l.NeBot] (h : S.Follows (P.step v D) X A p)
    (hc : L.FreezeContext M y bg) (hA : 0 ≤ A) (hp : 2 ≤ p) (hs : p ≤ (s:ℝ)) (hd : s ≤ d)
    (hx : ((P.step v D)).Landing bg y X φ d) (ha : ∀ᶠ x in m,X.anchor x ∈ W) (hg : P.PinPulse L bg y B A p d W v D F s) :
    S.Follows P (X.sweep bg v (X.heightPow s)) A (p+1) := by
  intro η hη
  have hs' : 0<s := Nat.cast_pos.mp (show 0 < (s:ℝ) by linarith)
  obtain ⟨δ,hδ,hh,he⟩ := (eventually_mem_nhdsWithin.and
    (((hx.lower hs' hd).discs_le (v:=v) (i:=i) hc hA hp hs hη).and (hg.test hx ha i))).exists
  have hu : map (((P.step v D)).exposed bg X i) (X.part A p i δ) ≤ map (P.exposed bg (X.sweep bg v (X.heightPow s)) i) (((X.sweep bg v (X.heightPow s))).part A (p+1) i η) := by
    intro R hR
    change ∀ᶠ x in X.part A p i δ,((P.step v D)).exposed bg X i x ∈ R
    have hw : ∀ᶠ x in discs (X.part A p i δ) (X.heightPow s),P.exposed bg (X.sweep bg v (X.heightPow s)) i x ∈ R := hh hR
    filter_upwards [he,discs.every.mp hw] with x he hw
    rw [Profile.exposed,(he.endpoint he).1]
    exact hw _ he.1.1
  exact (h δ hδ).mono fun _ he => he.trans hu
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι} {a : α}
  {b : (ι→ℂ) → (ι→ℂ)} {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ} {i : Fin (n+1)} {M : ℝ}
variable [l.NeBot]
lemma Arrival.follows (h : Arrival T bg y P a b Z k) (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hu : 2≤U)
    (hv : T.MasterTrial y bg i (Z (i.val+1))) : (hv.sight hc hA hu).Follows P h.target A (U+1) := by
  intro η hη
  filter_upwards [TestPath.small_parameters one_pos,TestPath.small_parameters (half_pos hη),h.read i] with δ hd he hr
  have ha := h.active i δ hd η (he.2.trans_lt (half_lt_self hη))
  refine (map_congr ?_).le.trans (map_mono ha)
  filter_upwards [hr] with x hx
  exact Prod.ext hx.eq_of_nhds (congrFun h.place x).symm
lemma DeckArrival.follows {F : SampleSet L bg y} (h : DeckArrival F P b k) (i : Fin (n+1)) :
    (F.H.sight i).Follows P h.target F.A (F.p+1) := by
  intro η hη
  filter_upwards [TestPath.small_parameters (half_pos hη)] with δ hd
  change map (fun x => (F.D.raw bg i x,x.2)) _ ≤ _
  rw [h.read i]
  unfold Profile.exposed
  rw [h.place]
  exact map_mono (h.active i δ η hd.1.le (hd.2.trans_lt (half_lt_self hη)))
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.ActiveLift
section -- module Hilbert16.Flags.Intrinsic.GateAnchors
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.PanelGate
variable {α : Type} {l : Filter α}
theorem gate_with_order {Q : ℝ → ℝ → ℝ → Set α → ℕ → Prop}
    (h : ∀ B p,2 ≤ p → ∀ᶠ A in atTop,∃ V ∈ l,∃ d,Q A B p V d) :
    ∀ᶠ g : PanelGate l in atTop,∀ A B p d k,2 ≤ p → g.Enables A B p d k →
      ∃ V ∈ l,g.anchors A B p ⊆ V ∧ ∃ u ≤ k,Q A B p V u := by
  obtain ⟨a,ha⟩ := (gate_with_anchors h).exists
  have hz (B p : ℝ) (hp : 2 ≤ p) : ∀ᶠ A in atTop,∀ᶠ d : ℕ in atTop,∀ᶠ k : ℕ in atTop,
      ∃ V ∈ l,a.anchors A B p ⊆ V ∧ ∃ u ≤ k,Q A B p V u := by
    filter_upwards [eventually_ge_atTop (a.width B p)] with A hA
    obtain ⟨V,hV,hv,u,hu⟩ := ha A B p hp hA
    exact .of_forall fun _ => (eventually_ge_atTop u).mono fun _ hk => ⟨V,hV,hv,u,hk,hu⟩
  filter_upwards [gate_of_late (l:=l) hz,eventually_ge_atTop a] with g hg h A B p d k hp he
  obtain ⟨V,hV,hv,hu⟩ := hg A B p d k hp he
  exact ⟨V,hV,(h.2.2.2 _ _ _).trans hv,hu⟩
theorem restores : ∀ᶠ t : PanelGate l in atTop,∀ A B p d k,2 ≤ p → t.Enables A B p d k → d ≤ k :=
  gate_of_late fun _ _ _ => .of_forall fun _ => .of_forall eventually_ge_atTop
end Hilbert16.Flags.PanelGate
end
end -- module Hilbert16.Flags.Intrinsic.GateAnchors
section -- module Hilbert16.Flags.Intrinsic.ActiveGate
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Profile TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {M A B U p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
  {F : (ι→ℂ)→L[ℂ]ℂ} {i : Fin (n+1)} {d k s : ℕ} {W : Set α} {r : Option ℝ}
lemma Moving.nonempty_zone (T : L.Moving m A B U p r) [m.NeBot] (i : Fin (n+1)) (k : ℕ) :
    (T.points k (T.zone i)).NeBot := by
  have hm : Tendsto (fun x => (x,(T.stage k x:ℂ))) m (T.points k (T.core i 1)) := by
    intro V hV
    change ∀ᶠ x in m,(x,(T.stage k x:ℂ)) ∈ V
    filter_upwards [T.every.mp hV] with x hx
    have hu := (T.back k x).le
    exact hx _ ⟨hu,by simpa using ((T.D x).levels i ⟨one_pos,le_rfl⟩).pos _ hu |>.le⟩ le_rfl
  exact (hm.mono_right (T.core_zone i k ⟨one_pos,le_rfl⟩)).neBot
lemma Deck.late.nonempty [m.NeBot] (B : ℝ) : (Deck.late m B).NeBot :=
  (Deck.late.arrives (m:=m) (B:=B) (t:=fun _ => ((-B:ℝ):ℂ)) tendsto_id (.of_forall fun _ => le_rfl) tendsto_const_nhds).neBot
public def Profile.LiftsTo (P : Profile n ι) (Q : L.Register bg y) (A B p : ℝ) (W : Set α) (d : ℕ) :=
  0 < d ∧ ∀ {β : Type} {m : Filter β} [m.NeBot] {X : L.TargetFamily m B (Y:=((ι→ℂ)))} {φ : β→ℂ→((ι→ℂ))},
    P.Landing bg y X φ d → (∀ᶠ x in m,X.anchor x ∈ W) →
    ∀ {i : Fin (n+1)} {u : L.Sight bg y i},u.Follows P X A (p+1) → u ∈ Q.restrictions.active i
variable [l.NeBot] {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
theorem Profile.Pulses.lifts (hp : P.Pulses L bg y B A (p+1) v D F)
    (hc : L.FreezeContext M y bg) (ha : 0 ≤ A) (hq : 2≤p+1)
    (hr : ∃ k>0,∃ W ∈ l,P.Returns L bg y B A (p+1+1) k W S E H) :
    ∃ V ∈ l,∃ d,((P.step v D)).LiftsTo (Outward.triple S E H) A B p V d := by
  obtain ⟨k,hk,W,hW,hw⟩ := hr
  obtain ⟨t,ht⟩ := exists_nat_gt (p+1)
  obtain ⟨s,hks,hts,d,hd,hs,V,hV,hv⟩ := ((eventually_ge_atTop k).and ((eventually_ge_atTop t).and hp.pins)).exists
  refine ⟨V∩W,inter_mem hV hW,d,hs.trans_le hd,?_⟩
  intro β m hm X φ hx hz i u hu
  have he := hu.previous hc ha hq (ht.le.trans (Nat.cast_le.mpr hts)) hd hx (hz.mono fun _ h => h.1) hv
  have hh : Tendsto (fun x => (x,(0:ℂ))) m (discs m (X.heightPow s)) := by
    intro O ho
    exact (discs.every.mp ho).mono fun x h => h _ (by simp [heightPow])
  let _ := hh.neBot
  obtain ⟨w,h₁,h₂⟩ := (hw ((((hx.previous.lower hs hd).sweep v).lower hk hks))
    (discs.base.eventually (hz.mono fun _ h => h.2))).sights i
  exact ⟨w,h₁,he.restrict h₂⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.ActiveGate
section -- module Hilbert16.Flags.Intrinsic.Generated
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
open Box.GermRing
variable (C : Chart)
public structure Contains (R : C.box.GermRing) : Prop where
  operates : R.Operates
  ordinary : ∀ {g : C.box.Y → ℝ},AnalyticAt ℝ g C.box.b → g ∘ Prod.snd ∈ R.ring
  powers : ∀ a,C.W.monomial a ∈ R.ring
  seeds : ∀ f ∈ C.W.seeds,f ∈ R.ring
public def generated : C.box.GermRing where
  ring :=
    { carrier := {f | ∀ (R : C.box.GermRing),C.Contains R → f ∈ R.ring}
      zero_mem' := fun R _ => R.ring.zero_mem
      one_mem' := fun R _ => R.ring.one_mem
      add_mem' := fun hu hv R h => R.ring.add_mem (hu R h) (hv R h)
      mul_mem' := fun hu hv R h => R.ring.mul_mem (hu R h) (hv R h)
      neg_mem' := fun hu R h => R.ring.neg_mem (hu R h) }
  germ hf he R h := R.germ (hf R h) he
  constants c R _ := R.constants c
lemma generates : C.Contains C.generated where
  operates := by
    intro I _ F b s hf ht hs R h
    exact h.operates (fun i => hf i R h) ht hs
  ordinary hg R h := h.ordinary hg
  powers a R h := h.powers a
  seeds f hf R h := h.seeds f hf
variable {C} {R : C.box.GermRing}
lemma Contains.full_le (h : C.Contains R) : C.generated.full ≤ R.full :=
  fun _ hf => closed (P:=fun f => f ∈ C.generated.full)
    (fun _ hx => mem hx R h) (fun _ hx => analytic hx) (fun _ hx => partials hx) hf
lemma Contains.read (h : C.Contains R) {s : C.box.Y → ℝ} (hs : AnalyticAt ℝ s C.box.b) :
    s ∘ Prod.snd ∈ R.full := by
  let P := fun f : C.Scalar => ∃ g : C.box.Y → ℝ,AnalyticAt ℝ g C.box.b ∧ g ∘ Prod.snd =ᶠ[C.box.nearby] f
  have he : Tendsto Prod.snd C.box.nearby (𝓝 C.box.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  refine closed (P:=P) ?_ ?_ ?_ ⟨s,hs,.rfl⟩
  · rintro _ ⟨g,hg,hf⟩
    exact R.germ (h.ordinary hg) hf
  · rintro _ ⟨g,hg,hf⟩
    refine eventually_bind.mpr ?_
    filter_upwards [(he.eventually hg.eventually_analyticAt).filter_mono C.box.ranges_le_nearby,eventually_bind.mp hf] with x hx hf
    exact ((hx.comp analyticAt_snd).congr hf).eventually_analyticAt
  rintro f ⟨g,hg,hf⟩ v
  refine ⟨Scales.diff g v.2,Scales.analytic_diff hg _,?_⟩
  have hd : fderiv ℝ (g ∘ Prod.snd) =ᶠ[C.box.nearby] fderiv ℝ f := by
    exact eventually_bind.mpr ((eventually_bind.mp hf).mono fun _ he => Filter.EventuallyEq.fderiv (𝕜:=ℝ) he)
  filter_upwards [he.eventually hg.eventually_analyticAt,hd] with x hx hd
  change fderiv ℝ g x.2 v.2 = fderiv ℝ f x v
  rw [← hd,(hx.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).fderiv]
  rfl
end Hilbert16.Elimination.Chart
end
end -- module Hilbert16.Flags.Intrinsic.Generated
section -- module Hilbert16.Flags.Intrinsic.Pull
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
open Box.GermRing
variable {B : Box} (C : Chart) (R : B.GermRing) (g : B.X × B.Y → C.box.X × C.box.Y)
public def inputs (h : Tendsto g B.nearby C.box.nearby) : C.box.GermRing where
  ring :=
    { carrier := {f | f ∘ g ∈ R.ring}
      zero_mem' := R.ring.zero_mem
      one_mem' := R.ring.one_mem
      add_mem' := fun hu hv => R.ring.add_mem hu hv
      mul_mem' := fun hu hv => R.ring.mul_mem hu hv
      neg_mem' := fun hu => R.ring.neg_mem hu }
  germ hf he := R.germ hf (he.comp_tendsto h)
  constants c := R.constants c
variable {C R g} {f : C.Scalar}
lemma inputs_operate (h : Tendsto g B.nearby C.box.nearby) (ho : R.Operates) : (C.inputs R g h).Operates := by
  intro I _ F b s hf ht hs
  exact ho (F:=F ∘ g) hf (ht.comp h) hs
lemma generated_pull (h : Tendsto g B.nearby C.box.nearby)
    (hp : C.Contains (C.inputs R g h)) (hf : f ∈ C.generated.ring) : f ∘ g ∈ R.ring :=
  hf _ hp
lemma generated_lift {u : B.X × B.Y →L[ℝ] C.box.X × C.box.Y}
    (h : Tendsto g B.nearby C.box.nearby) (ha : ∀ x,AnalyticAt ℝ g x) (hd : ∀ x,HasFDerivAt g u x)
    (hp : C.Contains (C.inputs R g h)) (hf : f ∈ C.generated.full) : f ∘ g ∈ R.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨generated_pull h hp (mem hf),(h.eventually (analytic hf)).mono fun _ hx => hx.comp (ha _)⟩
  | succ k ih =>
    refine ⟨ih hf,fun v => (ih (partials hf (u v))).congr ?_⟩
    filter_upwards [h.eventually (analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x (hd x)).fderiv v).symm
lemma generated_sub (σ : ℕ → ℕ) (hs : StrictMono σ) :
    (C.sub σ hs).generated.full = C.generated.full := by
  let E := C.sub σ hs
  let a := ContinuousLinearMap.id ℝ (C.box.X × C.box.Y)
  have P : C.Contains (C.inputs E.generated a tendsto_id) :=
    ⟨inputs_operate tendsto_id E.generates.operates,E.generates.ordinary,E.generates.powers,E.generates.seeds⟩
  have Q : E.Contains (E.inputs C.generated a tendsto_id) :=
    ⟨inputs_operate tendsto_id C.generates.operates,C.generates.ordinary,C.generates.powers,C.generates.seeds⟩
  exact le_antisymm (fun _ h => generated_lift (R:=C.generated) (g:=a) (C:=E) tendsto_id (a.analyticAt) (fun _ => a.hasFDerivAt) Q h)
    (fun _ h => generated_lift (R:=E.generated) (g:=a) (C:=C) tendsto_id (a.analyticAt) (fun _ => a.hasFDerivAt) P h)
end Hilbert16.Elimination.Chart
end
end -- module Hilbert16.Flags.Intrinsic.Pull
section -- module Hilbert16.Flags.Intrinsic.Extension
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
public def Affine (a : X → Y) := ∃ (p : X →L[ℝ] Y) (c : Y),∀ x,a x = p x + c
namespace Affine
variable {a : X → Y} {b : Y → Z} {g : X → Z}
lemma linear (L : X →L[ℝ] Y) : Affine L := ⟨L,0,fun _ => (add_zero _).symm⟩
lemma ident : Affine (id : X → X) := linear (ContinuousLinearMap.id ℝ X)
lemma fst : Affine (Prod.fst : X × Y → X) := linear (ContinuousLinearMap.fst ℝ X Y)
lemma snd : Affine (Prod.snd : X × Y → Y) := linear (ContinuousLinearMap.snd ℝ X Y)
lemma comp (k : Affine b) (h : Affine a) : Affine (b ∘ a) := by
  obtain ⟨p,c,h⟩ := h
  obtain ⟨q,d,k⟩ := k
  exact ⟨q.comp p,q c+d,fun _ => by rw [comp_apply,k,h,map_add,add_assoc];rfl⟩
lemma pair (h : Affine a) (k : Affine g) : Affine (fun x => (a x,g x)) := by
  obtain ⟨p,c,h⟩ := h
  obtain ⟨q,d,k⟩ := k
  exact ⟨p.prod q,(c,d),fun x => Prod.ext (h x) (k x)⟩
lemma analytic (h : Affine a) (x) : AnalyticAt ℝ a x := by
  obtain ⟨p,c,h⟩ := h
  rw [funext h]
  exact (p.analyticAt x).add analyticAt_const
lemma derivative (h : Affine a) : ∃ u : X →L[ℝ] Y,∀ x,HasFDerivAt a u x := by
  obtain ⟨p,c,h⟩ := h
  rw [funext h]
  exact ⟨p,fun _ => p.hasFDerivAt.add_const c⟩
end Affine
variable {α β γ : Type} {D : System α} {E : System β} {T : System γ} {B J K : Box}
  (G : StateGraph D B) (H : StateGraph E J)
public structure Enlarges where
  first : J.X →L[ℝ] B.X
  second : J.Y → B.Y
  fill : J.Y × D.box.Y → E.box.Y
  affine : Affine second
  reshape : Affine fill
  inputs : Tendsto first J.free B.free
  base : second J.b = B.b
  index : Fin (D.n+1) → Fin (E.n+1)
  nodes : ∀ i x v y,D.node i (G.free (first x),y) = E.node (index i) (H.free x,fill (v,y))
  track : H.state =ᶠ[J.nearby] fun x => fill (x.2,G.state (first x.1,second x.2))
namespace Enlarges
variable {G H} {I : StateGraph T K} (P : G.Enlarges H)
public abbrev old (q : J.X × J.Y) : B.X × B.Y := (P.first q.1,P.second q.2)
lemma old_affine : Affine P.old := ((Affine.linear P.first).comp Affine.fst).pair (P.affine.comp Affine.snd)
lemma goes : Tendsto P.old J.ranges B.ranges := by
  have h := (P.affine.analytic J.b).continuousAt.tendsto
  rw [P.base] at h
  exact (P.inputs.comp tendsto_fst).prodMk (h.comp tendsto_snd)
lemma ambient : Tendsto P.old J.nearby B.nearby :=
  Box.nearby_map P.goes (.of_forall fun x => (P.old_affine.analytic x).continuousAt)
lemma scale (i : Fin (D.n+1)) : G.W.Z i.rev ∘ P.old =ᶠ[J.nearby] H.W.Z (P.index i).rev := by
  filter_upwards [P.track] with q h
  simp only [W,System.W,comp_apply,Fin.rev_rev,push,h]
  exact P.nodes i _ _ _
public def self (G : StateGraph D B) : G.Enlarges G where
  first := ContinuousLinearMap.id ℝ _
  second := id
  fill := Prod.snd
  affine := .ident
  reshape := .snd
  inputs := tendsto_id
  base := rfl
  index := id
  nodes _ _ _ _ := rfl
  track := .rfl
public def append (Q : H.Enlarges I) : G.Enlarges I where
  first := P.first.comp Q.first
  second := P.second ∘ Q.second
  fill w := Q.fill (w.1,P.fill (Q.second w.1,w.2))
  affine := P.affine.comp Q.affine
  reshape := Q.reshape.comp (Affine.fst.pair (P.reshape.comp ((Q.affine.comp Affine.fst).pair Affine.snd)))
  inputs := P.inputs.comp Q.inputs
  base := (congrArg P.second Q.base).trans P.base
  index := Q.index ∘ P.index
  nodes i x v y := (P.nodes i (Q.first x) (Q.second v) y).trans (Q.nodes _ x v _)
  track := by
    filter_upwards [Q.track,Q.ambient.eventually P.track] with q hq hp
    exact hq.trans (congrArg (fun t => Q.fill (q.2,t)) hp)
end Enlarges
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Extension
section -- module Hilbert16.Flags.Intrinsic.Protocol
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
public def AffineState := ∃ (a : B.Y →L[ℝ] D.box.Y) (c : D.box.Y),
  G.state =ᶠ[B.nearby] fun x => a x.2 + c
public inductive InitialValue (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.JetDisplaced bg (incline B.Y B.b) F g) :
      InitialValue bg (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | constant (z : ℂ) : InitialValue bg (fun _ => z)
  | ordinary {f : B.Scalar} (h : G.W.Regular f) : InitialValue bg (Complex.ofReal ∘ f)
  | add {f g} (h : InitialValue bg f) (k : InitialValue bg g) : InitialValue bg (f+g)
  | mul {f g} (h : InitialValue bg f) (k : InitialValue bg g) : InitialValue bg (f*g)
  | congr {f g} (h : InitialValue bg f) (he : f =ᶠ[B.nearby] g) : InitialValue bg g
public structure RealPivot (P : Parameter) (H : StateGraph D (P.box B)) (F : (P.box B).Scalar) (u : B.Scalar) : Prop where
  free : G.free = H.free
  center : G.c = H.c
  state : G.state =ᶠ[B.nearby] H.state ∘ P.sectionAt u
  limit : Tendsto u B.ranges (𝓝 P.c)
  analytic : ∀ᶠ x in B.ranges, AnalyticAt ℝ u x
  zero : F ∘ P.sectionAt u =ᶠ[B.nearby] 0
  base : Tendsto F (P.box B).ranges (𝓝 0)
  simple : ∃ c : ℝ,c ≠ 0 ∧ Tendsto (Scales.diff F (0,(0,1))) (P.box B).ranges (𝓝 c)
public structure Protocol where
  valid : ∀ {α D B}, StateGraph (α:=α) D B → B.GermRing → Prop
  operates : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → R.Operates
  ordinary : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R →
    ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ R.ring
  power : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → ∀ a,G.W.monomial a ∈ R.ring
  report : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → G.Reports R
  initial : ∀ {α D B} {G : StateGraph (α:=α) D B},G.AffineState →
    ∃ R bg,valid G R ∧ G.Linked bg ∧ ∀ {f},G.InitialValue bg (Complex.ofReal ∘ f) → f ∈ R.ring
  solve : ∀ {α D B} {G : StateGraph (α:=α) D B} {P H F u R},
    G.RealPivot P H F u → valid H R → F ∈ R.full →
    ∃ S,valid G S ∧ ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.ring
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Protocol
section -- module Hilbert16.Flags.Intrinsic.Source
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
public inductive Source : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.UniformAction (incline B.Y B.b) F g) : Source (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | constant (c : ℂ) : Source (fun _ => c)
  | real {f} (h : G.W.Regular f) : Source (Complex.ofReal ∘ f)
  | add {f g} (h : Source f) (k : Source g) : Source (f+g)
  | mul {f g} (h : Source f) (k : Source g) : Source (f*g)
  | congr {f g} (h : Source f) (he : f =ᶠ[B.nearby] g) : Source g
variable {G} {f : B.X × B.Y → ℂ}
lemma Source.sum {I : Type} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.Source (F i)) : G.Source (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Source.constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
variable (h : G.Linked bg)
include h
lemma Linked.source_velocity (v : B.X × B.Y) (p : Point D.n (ComplexSpace B.Y) →L[ℂ] ℂ) :
    G.Source (fun x => p (fderiv ℝ (G.pointAt (incline B.Y) Prod.snd) x v)) := by
  let Y := ComplexSpace B.Y
  let ξ := (incline B.Y : B.Y → Y)
  let τ := (Prod.snd : B.X × B.Y → B.Y)
  have hz := eventually_all.mpr fun i => (h.differential i).analytic
  have ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x :=
    .of_forall fun _ => ((incline B.Y).analyticAt _).comp analyticAt_snd
  have hd (i) := (h.differential i).regular v
  have hm (P : Y →L[ℂ] ℂ) : G.Source (fun x => P (fderiv ℝ (ξ ∘ τ) x v)) := by
    let L := (incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y)
    change G.Source (fun x => P (fderiv ℝ L x v))
    simp only [ContinuousLinearMap.fderiv]
    exact Source.constant _
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Source (f j) :=
    Source.mul (.real (hd j.rev)) (Source.constant _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Source.sum Finset.univ fun i _ => hf i).add (hm P)).congr ?_
  filter_upwards [hz,ha] with x hz ha
  have hx := (hasFDerivAt_pi.mpr (fun j : Fin (D.n+1) =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hz j.rev).differentiableAt.hasFDerivAt)).prodMk ha.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (G.pointAt ξ τ) x v =
      (fun j => (Scales.diff (G.W.Z j.rev) v x:ℂ),fderiv ℝ (ξ ∘ τ) x v) :=
    congrArg (fun d : B.X × B.Y →L[ℝ] Point D.n Y => d v) hx.fderiv
  let t := fun j : Fin (D.n+1) => (Scales.diff (G.W.Z j.rev) v x:ℂ)
  have hu : (∑ j, t j • u j) = (t,0) := by
    ext j <;> simp [u,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  change _ = p (fderiv ℝ (G.pointAt ξ τ) x v)
  rw [he,show (t,fderiv ℝ (ξ ∘ τ) x v) = (∑ j, t j • u j) + (0,fderiv ℝ (ξ ∘ τ) x v) by rw [hu]; simp,
    map_add,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply]
  rfl
variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {g : ComplexSpace B.Y → ℂ}
theorem Linked.source_diff_input (hf : D.M.UniformAction (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.Source (_root_.Hilbert16.Insertion.StateGraph.slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Source (Q i) :=
    (h.source_velocity v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Source.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced h.analytic).analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [_root_.Hilbert16.Insertion.StateGraph.slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]
theorem Linked.source_hol (hf : G.Source f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact h.extensible_analytic_input hf
  | constant _ => exact .of_forall fun _ => analyticAt_const
  | real h' => exact ((h'.derivatives h.differential).analytic).mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt
theorem Linked.source_slope_mem (hf : G.Source f) (v : B.X × B.Y) :
    G.Source (_root_.Hilbert16.Insertion.StateGraph.slope f v) := by
  induction hf with
  | input hf => exact h.source_diff_input hf v
  | constant _ => exact (Source.constant 0).congr (.of_forall fun _ => by simp [_root_.Hilbert16.Insertion.StateGraph.slope])
  | real h' =>
    refine (Source.real ((h'.derivatives h.differential).regular v)).congr ?_
    filter_upwards [(h'.derivatives h.differential).analytic] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.source_hol hf,h.source_hol hg] with x hx hy
    simp only [Pi.add_apply,_root_.Hilbert16.Insertion.StateGraph.slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.source_hol hf,h.source_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,_root_.Hilbert16.Insertion.StateGraph.slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht
omit h
variable (G)
public def sourceRing : Subring B.Scalar where
  carrier := {f | G.Source (Complex.ofReal ∘ f)}
  zero_mem' := .constant 0
  one_mem' := .constant 1
  add_mem' hf hg := Source.congr (hf.add hg) (.of_forall fun x => (Complex.ofReal_add _ _).symm)
  mul_mem' hf hg := Source.congr (hf.mul hg) (.of_forall fun x => (Complex.ofReal_mul _ _).symm)
  neg_mem' hf := Source.congr ((Source.constant (-1)).mul hf)
    (.of_forall fun x => by simp only [Pi.mul_apply,comp_apply,Pi.neg_apply,Complex.ofReal_neg,neg_one_mul])
variable {G}
include h
lemma Linked.source_smooth {f : B.Scalar} (hf : f ∈ G.sourceRing) : ∀ᶠ x in B.nearby,AnalyticAt ℝ f x :=
  (h.source_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
lemma Linked.source_derivative {f : B.Scalar} (hf : f ∈ G.sourceRing) (v) : Scales.diff f v ∈ G.sourceRing := by
  refine (h.source_slope_mem hf v).congr ?_
  filter_upwards [h.source_smooth hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v
lemma Linked.source_full {R : B.GermRing} (hr : G.sourceRing ≤ R.ring) : G.sourceRing ≤ R.full :=
  fun _ hf => Box.GermRing.closed (P:=fun f => f ∈ G.sourceRing) (fun _ ha => hr ha)
    (fun _ ha => h.source_smooth ha) (fun _ ha => h.source_derivative ha) hf
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Source
section -- module Hilbert16.Flags.Intrinsic.SourceCover
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} {bg} {p : J.X × J.Y → B.X × B.Y}
  {f : B.X × B.Y → ℂ}
theorem Source.covered (hf : G.Source f) (hh : H.Linked bg) (P : G.chart.Cover H.chart p) :
    H.InitialValue bg (f ∘ p) := by
  induction hf with
  | @input F g h =>
    have hv := h.jetMapped (rateMap P) (rateMap_faithful P) hh.analytic P.analytic P.base
    exact (InitialValue.input hv).congr ((rateMap_matches P).fun_comp F)
  | constant c => exact .constant c
  | real h => exact .ordinary (P.regular_pull.regular G.scales_analytic H.scales_analytic h)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih => exact ih.congr (he.comp_tendsto P.ambient)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.SourceCover
section -- module Hilbert16.Flags.Intrinsic.AffineInput
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Enlarges
open Flags Complexify Elimination
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} (P : G.Enlarges H)
include P in
theorem affine_state (h : G.AffineState) : H.AffineState := by
  obtain ⟨p,c,h⟩ := h
  have hv : Affine (fun x => p x + c) := ⟨p,c,fun _ => rfl⟩
  obtain ⟨q,d,hd⟩ := P.reshape.comp (Affine.ident.pair (hv.comp P.affine))
  refine ⟨q,d,?_⟩
  filter_upwards [P.track,P.ambient.eventually h] with x hx he
  exact hx.trans ((congrArg (fun y => P.fill (x.2,y)) he).trans (hd x.2))
lemma dep (i : Fin (D.n+1)) (hi : G.chart.positive i) : H.chart.positive (P.index i) := by
  apply (H.positive_iff _).mpr
  by_contra hn
  have h := P.nodes i 0 0 0
  rw [D.dependent ((G.positive_iff i).mp hi),E.free_node hn] at h
  simp only [map_zero] at h
  exact (Real.exp_ne_zero _) h
theorem covered : Nonempty (G.chart.Cover H.chart P.old) := by
  obtain ⟨p,c,hp⟩ := P.affine
  let s := fun y => extendArrow p y + incline B.Y c
  have he (y) : s (incline J.Y y) = incline B.Y (P.second y) := by
    simp only [s,extendArrow_eq,hp,map_add]
  exact ⟨⟨P.ambient,P.goes,P.index,P.dep,P.scale,s,
    ((extendArrow p).analyticAt _).add analyticAt_const,(he _).trans (congrArg _ P.base),.of_forall fun x => he x.2⟩⟩
end Hilbert16.Insertion.StateGraph.Enlarges
end
end -- module Hilbert16.Flags.Intrinsic.AffineInput
section -- module Hilbert16.Flags.Intrinsic.AffineJets
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
variable {G} {f : B.X × B.Y → ℂ}
lemma InitialValue.sum {I : Type} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.InitialValue bg (F i)) : G.InitialValue bg (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact InitialValue.constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
variable (h : G.Linked bg)
include h
variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {g : ComplexSpace B.Y → ℂ}
theorem Linked.initial_diff_input (hf : D.M.JetDisplaced bg (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.InitialValue bg (_root_.Hilbert16.Insertion.StateGraph.slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.InitialValue bg (Q i) :=
    ((h.source_velocity v (b.coord i).toContinuousLinearMap).covered h (Chart.Cover.refl _)).mul (.input (hf.line (b i)))
  refine (InitialValue.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced).analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [_root_.Hilbert16.Insertion.StateGraph.slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]
theorem Linked.initial_hol (hf : G.InitialValue bg f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf =>
    filter_upwards [(standard_linked h.analytic h.agrees).velocity.analytic,
      h.probe.interior.eventually hf.displaced.analytic] with x hx hu
    exact hu.restrictScalars.comp hx
  | constant _ => exact .of_forall fun _ => analyticAt_const
  | ordinary h' => exact ((h'.derivatives h.differential).analytic).mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt
theorem Linked.initial_slope_mem (hf : G.InitialValue bg f) (v : B.X × B.Y) :
    G.InitialValue bg (_root_.Hilbert16.Insertion.StateGraph.slope f v) := by
  induction hf with
  | input hf => exact h.initial_diff_input hf v
  | constant _ => exact (InitialValue.constant 0).congr (.of_forall fun _ => by simp [_root_.Hilbert16.Insertion.StateGraph.slope])
  | ordinary h' =>
    refine (InitialValue.ordinary ((h'.derivatives h.differential).regular v)).congr ?_
    filter_upwards [(h'.derivatives h.differential).analytic] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.initial_hol hf,h.initial_hol hg] with x hx hy
    simp only [Pi.add_apply,_root_.Hilbert16.Insertion.StateGraph.slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.initial_hol hf,h.initial_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,_root_.Hilbert16.Insertion.StateGraph.slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht
theorem Linked.initial_full {R : B.GermRing} (hr : ∀ {f},G.InitialValue bg (Complex.ofReal ∘ f) → f ∈ R.ring)
    {f : B.Scalar} (hf : G.InitialValue bg (Complex.ofReal ∘ f)) : f ∈ R.full := by
  let P := fun f : B.Scalar => G.InitialValue bg (Complex.ofReal ∘ f)
  have ha (f : B.Scalar) (hf : P f) : ∀ᶠ x in B.nearby,AnalyticAt ℝ f x :=
    (h.initial_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
  refine Box.GermRing.closed (P:=P) (fun _ hf => hr hf) ha ?_ hf
  intro f hf v
  refine (h.initial_slope_mem hf v).congr ?_
  filter_upwards [ha f hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.AffineJets
section -- module Hilbert16.Flags.Intrinsic.Flat
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
public structure FlatState where
  fn : B.Y → D.box.Y
  regular : AnalyticAt ℝ fn B.b
  reads : fn ∘ Prod.snd =ᶠ[B.nearby] G.state
variable {G}
lemma AffineState.flat (h : G.AffineState) : Nonempty G.FlatState := by
  obtain ⟨a,c,he⟩ := h
  exact ⟨⟨fun y => a y+c,(a.analyticAt B.b).add analyticAt_const,he.symm⟩⟩
namespace FlatState
variable (V : G.FlatState) {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
include V
lemma center : V.fn B.b = G.c := by
  have : B.ranges.NeBot := B.hits.neBot
  exact tendsto_nhds_unique ((V.regular.continuousAt.tendsto.comp tendsto_snd).congr'
    (V.reads.filter_mono B.ranges_le_nearby)) G.target
lemma linked : ∃ bg,G.Linked bg := by
  choose bg ha he using fun i => extend_local ((D.bg_analytic i _).comp V.regular)
  have ht : Tendsto Prod.snd B.nearby (𝓝 B.b) := tendsto_snd.mono_left B.nearby_le_blurred
  refine ⟨bg,fun i _ => ha i,?_⟩
  filter_upwards [ht.eventually (eventually_all.mpr he),V.reads] with w hw hv i _
  exact (hw i).trans (congrArg (Complex.ofReal ∘ D.bg i) hv)
lemma agrees (h : G.Linked bg) :
    ∀ᶠ y in 𝓝 B.b,∀ i,D.M.dep i → bg i (incline B.Y y) = D.bg i (V.fn y) := by
  filter_upwards [Box.ordinary_near ((h.agrees.and V.reads).filter_mono B.ranges_le_nearby)] with y hy
  obtain ⟨x,hx,he⟩ := ((B.hx.prodMk (tendsto_const_nhds (x:=y))).eventually hy).exists
  exact fun i hi => (hx i hi).trans (congrArg (Complex.ofReal ∘ D.bg i) he.symm)
public def phase (w : B.X × B.Y) : Space D.f := (G.free w.1,V.fn w.2)
public def view (w : B.X × B.Y) := D.sensed id (V.phase w,incline B.Y w.2)
lemma phase_eq : V.phase =ᶠ[B.nearby] G.push := V.reads.mono fun _ h => Prod.ext rfl h
lemma view_eq : V.view =ᶠ[B.nearby] G.pointAt (incline B.Y) Prod.snd :=
  V.phase_eq.mono fun x hx => congrArg (fun v => D.sensed id (v,incline B.Y x.2)) hx
lemma phase_target : Tendsto V.phase B.blurred (D.box.drift ×ˢ 𝓝 G.c) := by
  rw [← V.center]
  exact (G.free_blur.comp tendsto_fst).prodMk (V.regular.continuousAt.tendsto.comp tendsto_snd)
lemma terminal (w) : D.W.Z (Fin.last D.n) (V.phase w) = G.W.Z (Fin.last D.n) w := by
  change D.node (Fin.last D.n).rev _ = _
  rw [Fin.rev_last,D.free_node D.M.zero_free,G.terminal_value]
  rfl
lemma interior (h : G.Linked bg) : Tendsto V.view B.blurred (D.M.interiorFilter bg (incline B.Y B.b)) :=
  System.thick_interior G.total V.phase_target ((incline B.Y).continuous.continuousAt.tendsto.comp tendsto_snd)
    ((show Tendsto Prod.snd B.blurred _ from tendsto_snd).eventually (V.agrees h))
lemma phase_regular : ∀ᶠ x in B.blurred,AnalyticAt ℝ V.phase x := by
  filter_upwards [tendsto_snd.eventually V.regular.eventually_analyticAt] with w hw
  exact ((G.free.analyticAt _).comp analyticAt_fst).prod (hw.comp analyticAt_snd)
lemma view_regular : ∀ᶠ x in B.blurred,AnalyticAt ℝ V.view x := by
  filter_upwards [V.phase_regular] with x hx
  exact (AnalyticAt.pi fun i : Fin (D.n+1) => (Complex.ofRealCLM.analyticAt _).comp (((D.spec i.rev.rev).1 _).comp hx)).prod
    (((incline B.Y).analyticAt _).comp analyticAt_snd)
lemma finite (h : G.Linked bg) {f : B.Scalar} {c : ℝ} (hf : f ∈ (G.presented bg).ring)
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ g : B.Scalar,g =ᶠ[B.nearby] f ∧ (∀ᶠ w in B.blurred,AnalyticAt ℝ g w) ∧ Tendsto g B.blurred (𝓝 c) := by
  obtain ⟨U,hu,he⟩ := h.probe.bounded_trim hf (Box.bounded_of_limit ht)
  let g := Complex.re ∘ U.root ∘ V.view
  have he' : g =ᶠ[B.nearby] f := ((V.view_eq.fun_comp U.root).trans he).fun_comp Complex.re
  have hv := V.interior h
  have hu := hu.core.at_base
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (hu.2.2.comp hv)
  have : B.ranges.NeBot := B.hits.neBot
  have hc := tendsto_nhds_unique ((hl.mono_left B.ranges_le_blurred).congr' (he'.filter_mono B.ranges_le_nearby)) ht
  refine ⟨g,he',?_,hc ▸ hl⟩
  filter_upwards [V.view_regular,hv.eventually hu.2.1] with w hw ha
  exact (Complex.reCLM.analyticAt _).comp ((ha.restrictScalars (𝕜:=ℝ)).comp hw)
end FlatState
theorem AffineState.linked (h : G.AffineState) : ∃ bg,G.Linked bg := h.flat.some.linked
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Flat
section -- module Hilbert16.Flags.Intrinsic.TripleFirst
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ} [l.NeBot]
  {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
public def RaySet.Same (P : L.RaySet bg y) := ∀ i : Fin (n+1),P.X i.val =ᶠ[P.T.flank i 0] P.X (i.val+1)
theorem RaySet.first (h : ∀ P ∈ H,M ≤ P.A ∧ P.Same) :
    (RaySet.inner H).Fewer (Register.first L M bg y) := by
  constructor
  · rintro i _ ⟨P,hp,rfl⟩ F ⟨v,hv⟩
    exact ((P.tests.trial i).freezes P.hc P.hA P.hU (hv P.A (h P hp).1)).mono fun _ he => ⟨v,he⟩
  rintro q _ ⟨P,hp,i,hi,s,hs,he,rfl⟩
  exact ⟨i,hi,((h P hp).2 i).filter_mono hs,.rfl,false,he.le⟩
namespace Outward
theorem triple_first (hs : ∀ P ∈ S,M ≤ P.A ∧ ∀ i s,(∀ η>0,s ≤ P.D.overlap bg P.B i P.A P.p η) →
      P.D.previous bg P.base i =ᶠ[s] P.D.raw bg i)
    (he : ∀ P ∈ E,M ≤ P.A ∧ P.OwnPhase ∧ ∀ i,P.inputs i.val =ᶠ[P.T.moving.flank i 0] P.inputs (i.val+1))
    (hr : ∀ P ∈ H,M ≤ P.A ∧ P.Same) : (triple S E H).Fewer (Register.first L M bg y) := by
  have h := mixed_first hs he
  have hh : (Deck.SampleSet.register S (TestPath.FixedSet.register E)).Fewer (Register.first L M bg y) :=
    ⟨h.1,fun i _ hx => h.2 i (.inl hx)⟩
  refine (testing_fewer ..).trans (diagonal (E:=allSamples S E H) (hh.both (RaySet.first hr)) ?_)
  rintro i e ((⟨P,hp,s,_,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
  · exact (hs P hp).2 i s hu
  · exact (he P hp).2.2 i
  exact (hr P hp).2 i
end Outward
namespace GateTriple
variable (R : L.GateTriple bg y)
public structure Diagonal : Prop where
  pair : R.toGateRegister.Diagonal
  rays : ∀ d k P,P ∈ R.rays d k → ∀ v,(P.delay v).Same
theorem Diagonal.first {R : L.GateTriple bg y} (h : R.Diagonal) (M : ℝ) :
    ∀ᶠ g in atTop,(R.register g).Fewer (Register.first L M bg y) := by
  filter_upwards [eventually_ge_atTop (PanelGate.basic l M)] with g hg
  refine Outward.triple_first ?_ ?_ ?_
  · rintro P ⟨k,hp,he⟩
    exact ⟨(he.weaken hg).1,h.pair.samples k P hp⟩
  · rintro P ⟨d,k,hp,he,_⟩
    exact ⟨(he.weaken hg).1,h.pair.individuals d k P hp⟩
  rintro _ ⟨P,d,k,v,hp,he,_,_,rfl⟩
  exact ⟨(he.weaken hg).1,h.rays d k P hp v⟩
end GateTriple
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.TripleFirst
section -- module Hilbert16.Flags.Intrinsic.RawDiagonal
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {a : α}
  {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ}
lemma Arrival.diagonal [m.NeBot] (h : Arrival T bg y .empty a id Z k) (i : Fin (n+1)) :
    Z i.val =ᶠ[T.flank i 0] Z (i.val+1) := by
  have he (j : Fin (n+1)) : Profile.empty.regained bg h.target j =ᶠ[(T.points 0 (T.zone 0))] Z 0 := by
    rw [h.bottom]
    filter_upwards [h.offset] with x hx
    have hu := sub_eq_zero.mp (show h.target.ord x-h.pilot x=0 from hx)
    rw [Profile.regained,Profile.proposed,Profile.empty_restore,h.anchor,h.place,hu]
    rfl
  have hs := (T.flank_le i 0).trans (T.zone_le (Fin.zero_le i) 0)
  have hv := ((h.read i).joint (.inl rfl) (.inr rfl)).trans ((he i).filter_mono hs)
  refine EventuallyEq.trans ?_ hv.symm
  by_cases hi : i=0
  · subst i;exact .rfl
  have hu : i.val=(prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    change _ = i.val-1+1;omega
  rw [hu]
  exact ((h.read (prev i)).joint (.inr rfl) (.inr rfl)).trans ((he _).filter_mono hs)
variable [l.NeBot]
theorem rawTriple_diagonal : ((rawTriple L bg y Profile.empty starts id)).Diagonal := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro k F ⟨φ,hm,hφ,hd,hb⟩ i s _
    have he (j : Fin (n+1)) : F.D.raw bg j=F.base := by
      rw [hb]
      nth_rw 1 [hd]
      funext x
      change L.jointPoint bg _ (_,Profile.empty.restore L bg _ _) = _
      rw [Profile.empty_restore]
      change L.jointPoint bg _ (_,predictFrom k (φ x.1) (φ x.1) x.2)=_
      rw [predictFrom,sub_self,add_zero]
      rfl
    rw [previous,he i,he (prev i),ite_self]
  · rintro d k F h
    obtain ⟨u⟩ := GeneratesRay.arrives h
    exact ⟨h.2.1.1,u.diagonal⟩
  rintro d k F h v
  obtain ⟨u⟩ := GeneratesBatch.arrives h v
  exact u.diagonal
theorem rawTriple_first (M : ℝ) :
    ∀ᶠ t in atTop,((rawTriple L bg y .empty starts (Profile.empty.ordinary L bg)).register t).Fewer (Register.first L M bg y) := by
  rw [Profile.empty_ordinary]
  exact rawTriple_diagonal.first M
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.RawDiagonal
section -- module Hilbert16.Flags.Intrinsic.FlatGeometry
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α}
    {G : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
namespace FlatState
variable (V : G.FlatState) (hg : G.Linked bg)
include hg
lemma start_interior : (RealProfile.axisFilter (D.wide) bg RealProfile.starts (realCoords B.Y B.b)) ≤ ((D.wide)).interiorFilter bg (incline B.Y B.b) := by
  unfold RealProfile.axisFilter
  refine iSup_le fun R => ?_
  let X : ((D.wide)).ArcCenters (RealProfile.moving D.swell R ×ˢ 𝓝 (realCoords B.Y B.b)) R (realCoords B.Y B.b) :=
    ⟨fun x => x.1.1,tendsto_fst.comp tendsto_fst,fun x => x.1.2,
      (tendsto_snd.comp tendsto_fst).eventually (eventually_mem_principal (Ici (-R))),Prod.snd,tendsto_snd⟩
  exact X.interior hg.analytic hg.symmetric
include V
lemma joint_start : ∀ᶠ x in B.blurred,((D.wide)).jointPoint bg (((D.nearbyAnchor ∘ G.free ∘ Prod.fst : (B.X × B.Y) → α)) x) (0,incline B.Y x.2)=V.view x := by
  have ha : Tendsto ((D.nearbyAnchor ∘ G.free ∘ Prod.fst : (B.X × B.Y) → α)) B.blurred D.swell := D.anchor_far G.total |>.comp (G.free_blur.comp tendsto_fst)
  filter_upwards [ha.eventually ((D.wide)).eventually_ready,tendsto_snd.eventually (V.agrees hg)] with x ha hb
  have he (i) : (V.view x).1 i = (D.node i (V.phase x):ℂ) := by
    change (D.node i.rev.rev (V.phase x):ℂ)=_
    rw [Fin.rev_rev]
  have ht : ((D.wide)).Balanced bg (V.view x) := by
    intro i hi
    simp_rw [he]
    rw [D.dependent hi]
    push_cast
    change _ = Complex.exp (_ + bg i (incline B.Y x.2))
    rw [hb i hi];rfl
  refine (((D.wide)).joint_balanced _ _ _).unique ht rfl fun i hi => ?_
  let b := fun j (_ : ℂ) => (((D.wide)).background j (((D.nearbyAnchor ∘ G.free ∘ Prod.fst : (B.X × B.Y) → α)) x):ℂ)
  rw [he,D.free_node hi]
  change Complex.exp (((D.wide)).jointPath (((D.nearbyAnchor ∘ G.free ∘ Prod.fst : (B.X × B.Y) → α)) x) bg i _) = ((G.free x.1) (D.index hi):ℂ)
  rw [((D.wide)).jointPath_free hi b,comp_apply,((D.wide)).path_anchor ha (fun _ _ => rfl) _,←Complex.ofReal_exp]
  change (Real.exp (Real.log (((D.wide)).scale i (((D.nearbyAnchor ∘ G.free ∘ Prod.fst : (B.X × B.Y) → α)) x))):ℂ)=_
  rw [Real.exp_log (ha.positive i)]
  exact congrArg Complex.ofReal (D.anchor_free G.total hi (G.free x.1))
theorem geometry : G.AxisGeometry (D.wide) bg (realCoords B.Y B.b) .empty RealProfile.starts (Profile.Columns.start (n:=D.n) (E:=B.Y)) V.view (RealProfile.axisFilter (D.wide) bg RealProfile.starts (realCoords B.Y B.b)) := by
  have ha : Tendsto ((D.nearbyAnchor ∘ G.free ∘ Prod.fst : (B.X × B.Y) → α)) B.blurred D.swell := D.anchor_far G.total |>.comp (G.free_blur.comp tendsto_fst)
  refine AxisGeometry.of_samples (Profile.Columns.start (n:=D.n) (E:=B.Y)) rfl ha ?_ V.view_regular ?_ ?_
  · filter_upwards [V.joint_start hg] with x hx
    change ((D.wide)).jointPoint bg (((D.nearbyAnchor ∘ G.free ∘ Prod.fst : (B.X × B.Y) → α)) x) (0,Complexify.lift (realCoords B.Y B.b) + (incline B.Y x.2 - Complexify.lift (realCoords B.Y B.b)))=_
    rw [add_sub_cancel];exact hx
  · refine .of_forall fun x => ?_
    change (D.W.Z (0 : Fin (D.n+1)).rev (V.phase x):ℂ)=_
    rw [Fin.rev_zero,V.terminal]
  filter_upwards [V.view_eq] with x hx i
  rw [hx];rfl
end FlatState
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.FlatGeometry
section -- module Hilbert16.Flags.Variations.Views
noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
variable {γ : Type} {r : Filter γ} {u : β → Point n (ι→ℂ)} {w : γ → Point n (ι→ℂ)}
  {V : β → ℝ} {k : Fin (n+1)} {j : Junction n (ι→ℂ)} {R : L.Register bg y}
  {T : Profile n ι} {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
omit [l.NeBot] in
lemma samples_recovered (hs : samples L k w (recoveredPlace ∘ w) bg F S r) (h : map u m ≤ map w r) :
    samples L k u ((recoveredPlace ∘ u)) bg F S m := by
  intro N
  obtain ⟨d,hd,a,ha⟩ := hs N
  have hw : ∀ᶠ z in map w r,L.FrozenAt bg k F S N d (jetPrice k z (recoveredPlace z) a) z :=
    eventually_map.mpr ha
  exact ⟨d,hd,a,eventually_map.mp (hw.filter_mono h)⟩
omit [l.NeBot] in
lemma Profile.Guarded.recovered (hs : T.Guarded L bg k w (recoveredPlace ∘ w) r) (h : map u m ≤ map w r) :
    T.Guarded L bg k u ((recoveredPlace ∘ u)) m := by
  refine hs.mono ?_
  rintro P v D ⟨⟨S,hS⟩,a,W,ha⟩
  have hw : ∀ᶠ z in map w r,P.slope L bg v D k z ∈ Profile.safe W := eventually_map.mpr ha
  exact ⟨⟨S,samples_recovered hS h⟩,a,W,eventually_map.mp (hw.filter_mono h)⟩
namespace Register
public def Watches (R : L.Register bg y) := (R.observed hc).Fewer R
theorem watches_observed : (R.observed hc).Watches hc :=
  ⟨fun _ _ h => h.elim id Or.inr,fun _ _ h => h⟩
public structure Views (R : L.Register bg y) (i k : Fin (n+1)) (u : β → (Point n (ι→ℂ))) (m : Filter β) : Prop where
  adjacent : k=i ∨ k.val+1=i.val
  border : ∃ side,Tendsto u m (L.sampleBorder y bg i side)
  formulas : ∀ F ∈ R.panel.fields (k.val+1),∃ S,samples L k u (recoveredPlace ∘ u) bg F S m
  guarded : ∀ P : Profile n ι,P.Safety R → P.Guarded L bg k u (recoveredPlace ∘ u) m
include hc in
theorem views_border (hk : k=i ∨ k.val+1=i.val) (hk' : k=i ∨ k=prev i)
    (hw : Tendsto w r (L.sampleBorder y bg i side)) (hs : borderSight hc hk' hw ∈ R.active k) (h : map u m ≤ map w r) :
    R.Views i k u m := by
  refine ⟨hk,⟨side,h.trans hw⟩,?_,?_⟩
  · intro F hF
    obtain ⟨S,hS⟩ := samples_border hc hk' R hw hs hF
    exact ⟨S,samples_recovered hS h⟩
  intro P hP
  obtain ⟨_,hg⟩ := (hP.guarded hs).exists
  exact Profile.Guarded.recovered hg h
variable (hl : R.Linked) (ho : R.Watches hc) (hj : j ∈ R.edge i.val)
include hl ho hj
theorem views_upper (h : map u m ≤ map j.before j.l) : R.Views i i u m := by
  obtain ⟨_,side,hb⟩ := hl _ _ hj
  exact views_border hc (.inl rfl) (.inl rfl) hb.le (ho.1 _ (R.sees_upper hc hj hb)) h
theorem views_lower (hk : k.val+1=i.val) (h : map u m ≤ map j.after j.l) : R.Views i k u m := by
  have hi : i ≠ 0 := by intro h; rw [h] at hk; simp at hk
  have he : k=prev i := by apply Fin.ext; change k.val=i.val-1; omega
  obtain ⟨hp,side,hb⟩ := hl _ _ hj
  have hv := (hp.2 hi).single hc hb
  exact views_border hc (.inr hk) (.inr he) hv.le (ho.1 _ (R.sees_lower hc hj hk he hv)) h
end Register
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Variations.Views
section -- module Hilbert16.Flags.Intrinsic.MirrorObserved
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
open Complex
open scoped ComplexConjugate
variable {M : ℝ} (hc : L.FreezeContext M y bg) {i k : Fin (n+1)}
omit [Fintype ι] in
lemma recoveredPlace_star (x : (Point n (ι→ℂ))) (hx : (x.1 0).im ≠ 0) :
    recoveredPlace (star x)=conj (recoveredPlace x) := by
  have ha (z : ℂ) (h : z.im≠0) : z.arg ≠ Real.pi := fun he => h (arg_eq_pi_iff.mp he).2
  have hb : (Complex.log (x.1 0)).im≠0 := by
    rw [Complex.log_im]
    exact fun he => hx (arg_eq_zero_iff.mp he).2
  change Complex.log (Complex.log (conj (x.1 0)))=conj (Complex.log (Complex.log (x.1 0)))
  rw [log_conj _ (ha _ hx),log_conj _ (ha _ hb)]
lemma Sight.reflected_border {β γ : Type} {m : Filter β} {s : Filter γ} {u : β→(Point n (ι→ℂ))} {w : γ→(Point n (ι→ℂ))}
    {a b : Bool} (hk : k=i ∨ k=prev i)
    (hu : Tendsto u m (L.sampleBorder y bg i a)) (hw : Tendsto w s (L.sampleBorder y bg i b))
    (he : map (star ∘ u) m ≤ map w s) : (borderSight hc hk hu).Reflected (borderSight hc hk hw) := by
  refine Reflected.of_mono (.of_forall fun δ S hS => ?_)
  change ∀ᶠ x in m,(star (u x),conj (recoveredPlace (u x))) ∈ S
  have hh : ∀ᶠ x in m,(star (u x),recoveredPlace (star (u x))) ∈ S := he (show {x | (x,recoveredPlace x)∈S} ∈ map w s from hS)
  filter_upwards [hh,hu.eventually (hc.off_axis i a)] with x hx he
  rwa [recoveredPlace_star _ he] at hx
namespace Register
variable {C : L.Register bg y}
theorem Mirrored.observed (hm : C.Mirrored) (hl : C.Linked) : (C.observed hc).Mirrored := by
  refine ⟨?_,hm.edges,hm.strict⟩
  intro q F hF
  have hv := (C.observed hc).fields_iff.mp hF
  have hf := hm.fields q F (C.fields_iff.mpr fun i hi s hs => hv i hi s (.inl hs))
  refine (C.observed hc).fields_iff.mpr ?_
  rintro k hk s (hs|⟨j,hj,b,hb,rfl⟩|⟨i,j,hj,hi,hk',b,hb,rfl⟩)
  · exact C.fields_iff.mp hf k hk s hs
  · obtain ⟨p,hp,he⟩ := hm.edges _ _ hj
    obtain ⟨_,a,ha⟩ := hl k p hp
    have hu : map (star ∘ j.before) j.l ≤ map p.before p.l := fun S hS => he.read (fun _ x _ => x∈S) hS
    exact (Sight.reflected_border hc (.inl rfl) hb.le ha.le hu).tests
      (hv k hk _ (C.sees_upper hc hp ha)) hc.symm
  obtain ⟨p,hp,he⟩ := hm.edges _ _ hj
  obtain ⟨ht,a,ha⟩ := hl i p hp
  have hn : i≠0 := by intro he;rw [he] at hi;simp at hi
  have hh := (ht.2 hn).single hc ha
  have hu : map (star ∘ j.after) j.l ≤ map p.after p.l := fun S hS => he.read (fun _ _ x => x∈S) hS
  exact (Sight.reflected_border hc (.inr hk') hb.le hh.le hu).tests
    (hv k hk _ (C.sees_lower hc hp hi hk' hh)) hc.symm
end Register
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.MirrorObserved
section -- module Hilbert16.Flags.Intrinsic.RayLimits
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
namespace RaySet
variable (P : L.RaySet bg y)
public structure Limited (D : Tree n (ι→ℂ) (n+1)) (c : ℂ) : Prop where
  active : ∀ i,(P.sight i).Reaches (D.centralBranch (i.val+1)).root c
  flank : ∀ i,Tendsto ((D.centralBranch i.val).root ∘ P.X i.val) (P.T.flank i 0) (𝓝 c) ∧
    ∀ t ∈ (D.centralBranch (i.val+1)).support.set,t < 0 → ∀ d,Expansion.Estimate
      (P.T.flank i 0) (fun x => (P.W i x).re)
      (Tree.crossingTerm (P.X i.val) (P.W i) (D.centralBranch (i.val+1)) t) d
variable {q v : ℕ}
theorem delay_limited (hv : q+2*D.trimCost ≤ v) (hc : D.Cleared J 0)
    (ht : ((P.T.delay q)).Traversal P.W P.X J D) (hs : ((P.T.delay q)).SidePhase P.W)
    (he : ((P.T.delay q)).EdgeError P.W P.X 0 D le_rfl)
    (hz : Tendsto (fun x => D.centerValue (P.X 0 x).2) (((P.T.delay q)).points 0 (((P.T.delay q)).zone 0)) (𝓝 c)) :
    (P.delay v).Limited D c := by
  have hk := ht.active_centers hc hs he hz
  constructor
  · intro i
    refine (hk.branch i.isLt).1.mono fun e h => ?_
    have hu : ((P.T.delay v)).points 0 (P.T.active i e) ≤ ((P.T.delay q)).points (2*D.trimCost) (P.T.active i e) := by
      rw [Moving.delay_points,Moving.delay_points,add_zero]
      exact P.T.later hv
    exact h.mono_left hu
  intro i
  have hu (k : ℕ) (hl : k ≤ 2*D.trimCost) : ((P.T.delay v)).flank i 0 ≤ ((P.T.delay q)).flank i k := by
    rw [Moving.delay_flank,Moving.delay_flank,add_zero]
    exact P.T.flank_later i (by omega)
  have hn := (ht.exclude hs hc).branch i.isLt
  obtain ⟨K,hK,hw⟩ := ht.ends
  have hf : Tendsto (fun x => (D.centralBranch (i.val+1)).centerValue (P.X 0 x).2)
      (((P.T.delay q)).points 0 (((P.T.delay q)).zone 0)) (𝓝 c) := by rw [Tree.centralBranch_value _ i.isLt];exact hz
  have ha := (hk.branch i.isLt).flank_child (hc.zero_branch i.isLt) (hw.mem.mono fun _ h => hK h) hf
  rw [Tree.centralBranch_next _ i.isLt] at ha
  refine ⟨ha.mono_left (hu _ le_rfl),fun t h₁ h₂ d => ?_⟩
  obtain ⟨C,hC⟩ := hn.1 t h₁ h₂ d
  exact ⟨C,hC.filter_mono (hu _ (by omega))⟩
variable {H : Set (L.RaySet bg y)}
theorem inner_limits (h : ∀ P ∈ H,P.Limited D c) : (inner H).Limits D c := by
  constructor
  · rintro i _ _ ⟨P,hp,rfl⟩;exact (h P hp).active i
  · rintro i _ _ ⟨P,hp,j,hj,s,hs,_,rfl⟩
    have : j=i := Fin.ext hj
    subst j
    exact ((h P hp).flank i).1.mono_left hs
  rintro i _ _ ⟨P,hp,j,hj,s,hs,_,rfl⟩ t ht hv d
  have : j=i := Fin.ext hj
  subst j
  obtain ⟨C,hC⟩ := ((h P hp).flank i).2 t ht hv d
  exact ⟨C,hC.filter_mono hs⟩
end RaySet
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.RayLimits
section -- module Hilbert16.Flags.Intrinsic.TripleLimits
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
namespace Register
variable {P Q : L.Register bg y}
omit [l.NeBot] in
lemma Limits.fewer (h : P.Fewer Q) (hh : Q.Limits D c) : P.Limits D c :=
  ⟨fun i hi u hu => hh.active i hi u (h.1 i hu),fun i hi u hu => hh.edge i hi u (h.2 _ hu),
    fun i hi u hu => hh.exclude i hi u (h.2 _ hu)⟩
omit [l.NeBot] in
lemma Limits.join (h : P.Limits D c) (g : Q.Limits D c) : (P.join Q).Limits D c :=
  ⟨fun i hi u hu => hu.elim (h.active i hi u) (g.active i hi u),
    fun i hi u hu => hu.elim (h.edge i hi u) (g.edge i hi u),
    fun i hi u hu => hu.elim (h.exclude i hi u) (g.exclude i hi u)⟩
end Register
namespace Outward
variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
theorem triple_limits (hc : D.Cleared J 0) (he : ∀ P ∈ E,P.Complete D J c) (hr : ∀ P ∈ H,P.Limited D c)
    (hv : ∀ P ∈ S,P.D.Coverage bg P.B P.A P.p c D le_rfl)
    (hb : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (hz : ∀ P ∈ S,Tendsto (fun x => D.centerValue (P.base x).2) (Deck.late P.m P.B) (𝓝 c)) :
    (triple S E H).Limits D c := by
  have hm := Deck.SampleSet.limits (TestPath.FixedSet.limits hc he) hc hv hb hz
  refine Register.Limits.fewer (testing_fewer ..) (limits (E:=allSamples S E H) (hm.join (RaySet.inner_limits hr)) ?_)
  rintro i e ((⟨P,hp,s,hw,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
  · have hh : s ≤ Deck.late P.m P.B := ((hu 1 one_pos).trans inf_le_left).trans inf_le_left
    exact (hv P hp).adjacent hc ((hb P hp).filter_mono hh) ((hz P hp).mono_left hh) hw hu
  · exact (he P hp).flank hc i
  exact (hr P hp).flank i
theorem triple_ends (hs : ∀ P ∈ S,∀ᶠ x in Deck.late P.m P.B,(P.base x).2 ∈ J)
    (he : ∀ P ∈ E,∀ᶠ x in P.T.moving.points 0 (P.T.moving.zone 0),(P.inputs 0 x).2 ∈ J)
    (hr : ∀ P ∈ H,∀ᶠ x in P.T.points 0 (P.T.zone 0),(P.X 0 x).2 ∈ J) : (triple S E H).EndsIn J := by
  have hu : (innerTriple S E H).EndsIn J := by
    rintro j (hj|⟨P,hp,i,hi,s,h₁,h₂,rfl⟩)
    · exact Deck.SampleSet.ends (TestPath.FixedSet.ends he) hs j hj
    have : i=0 := Fin.ext hi
    subst i
    exact (hr P hp).filter_mono (h₁.trans (P.T.flank_le 0 0))
  have hh : ((together S E H).register (innerTriple S E H)).EndsIn J := by
    refine ends (E:=allSamples S E H) hu ?_
    rintro e ((⟨P,hp,s,hw,hu,rfl⟩|⟨P,hp,ht,hx,rfl⟩)|⟨P,hp,rfl⟩)
    · change ∀ᶠ x in s,(P.D.previous bg P.base 0 x).2 ∈ J
      rw [Deck.previous,if_pos rfl]
      exact (hs P hp).filter_mono (((hu 1 one_pos).trans inf_le_left).trans inf_le_left)
    · exact (he P hp).filter_mono (P.T.moving.flank_le 0 0)
    exact (hr P hp).filter_mono (P.T.flank_le 0 0)
  exact fun j hj => hh j ((testing_fewer ..).2 _ hj)
end Outward
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Intrinsic.TripleLimits
section -- module Hilbert16.Flags.Intrinsic.ArrivalEnds
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
variable {β : Type} {m : Filter β} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {a : α} {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ} {J : Set (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} (h : Readiness L bg y P g M)
lemma Arrival.ends (hv : Arrival T bg y P a (P.ordinary L bg) Z k) (ho : P.OrdinaryReady (lift y))
    (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y)) : ∃ K ⊆ J,T.Endpoints Z K := by
  obtain ⟨u,hu,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hj (ho.analytic (L:=L) (bg:=bg)).eventually_analyticAt)
  refine ⟨(P.ordinary L bg) '' Metric.closedBall (lift y) u,image_subset_iff.mpr fun _ hx => (he hx).1,
    (isCompact_closedBall _ _).image_of_continuousOn (fun _ hx => (he hx).2.continuousAt.continuousWithinAt),?_⟩
  rw [hv.bottom]
  exact (hv.near.eventually (Metric.closedBall_mem_nhds (lift y) hu)).mono fun _ hx => ⟨_,hx,rfl⟩
lemma Arrival.limit (hv : Arrival T bg y P a (P.ordinary L bg) Z k) (ho : P.OrdinaryReady (lift y))
    (hh : ContinuousAt D.centerValue (lift y)) :
    Tendsto (fun x => D.centerValue (Z 0 x).2) (T.points 0 (T.zone 0)) (𝓝 (D.centerValue (lift y))) := by
  rw [hv.bottom]
  have ht := (ho.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp hv.near
  rw [ho.value] at ht
  exact hh.tendsto.comp ht
lemma Generates.ends {F : SampleSet L bg y} (hf : Generates L bg y P g (P.ordinary L bg) k F)
    (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y)) : ∀ᶠ x in late F.m F.B,(F.base x).2 ∈ J := by
  obtain ⟨φ,_,hv,_,he⟩ := hf
  rw [he]
  exact (hv F.B).limit.eventually hj
lemma Generates.limit {F : SampleSet L bg y} (hf : Generates L bg y P g (P.ordinary L bg) k F)
    (ho : P.OrdinaryReady (lift y)) (hh : ContinuousAt D.centerValue (lift y)) :
    Tendsto (fun x => D.centerValue (F.base x).2) (late F.m F.B) (𝓝 (D.centerValue (lift y))) := by
  obtain ⟨φ,_,hv,_,he⟩ := hf
  rw [he]
  have ht := (hv F.B).end_limit (L:=L) (bg:=bg) (a:=F.D.a) (ho.analytic (L:=L) (bg:=bg))
  rw [ho.value] at ht
  exact hh.tendsto.comp ht
include h in
theorem Readiness.ends [l.NeBot] (t : PanelGate l) (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y)) : (((rawTriple L bg y P g (P.ordinary L bg))).register t).EndsIn J := by
  refine Outward.triple_ends (fun _ ⟨k,hk,_⟩ => Generates.ends hk hj) ?_ ?_
  · rintro _ ⟨_,_,he,_,_⟩
    obtain ⟨hv⟩ := GeneratesRay.arrives he
    obtain ⟨K,hK,hv⟩ := hv.ends h.ready hj
    exact hv.mem.mono fun _ hx => hK hx
  rintro _ ⟨F,d,k,u,hf,_,_,_,rfl⟩
  obtain ⟨hv⟩ := GeneratesBatch.arrives hf u
  obtain ⟨K,hK,hv⟩ := hv.ends h.ready hj
  exact hv.mem.mono fun _ hx => hK hx
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.ArrivalEnds
section -- module Hilbert16.Flags.Intrinsic.VoyageLimits
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q k : ℕ}
    {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
    {X : ℕ → β × ℂ → Point n Y} {W : Fin (n+1) → β × ℂ → ℂ}
    {D : Tree n Y q} {b : q ≤ n+1}
lemma EdgeDecay.error (h : T.EdgeDecay W X k D b) (hp : T.SidePhase W) : T.EdgeError W X k D b := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨h.1.tendsto (hp.large _ _),ih h.2⟩
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)}
    (h : Readiness L bg y P g M) {t : PanelGate l}
include h
theorem Readiness.moving_limits (hc : D.Cleared J 0) (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y))
    (hh : ContinuousAt D.centerValue (lift y)) (hf : (((rawTriple L bg y P g (P.ordinary L bg))).register t).panel.Fits J D) :
    ∀ᶠ u in atTop,∀ F ∈ ((rawGate L bg y P g (P.ordinary L bg))).samples u,F.D.Coverage bg F.B F.A F.p (D.centerValue (lift y)) D le_rfl := by
  have hm := (((rawTriple L bg y P g (P.ordinary L bg))).pair t).fits hf
  have hv (B p : ℝ) (hp : 2 ≤ p) : ∀ᶠ A in atTop,∀ᶠ d : ℕ in atTop,∀ᶠ k : ℕ in atTop,
      ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} (ha : Tendsto a m l) {φ : β→ℂ→((ι→ℂ))},
        (∀ B',Pilot m B' y φ) → (restored P L bg a ha d k (state g a φ) φ).Coverage bg B A p (D.centerValue (lift y)) D le_rfl := by
    let H := back B D
    have hB : B ≤ H+2 := by unfold H back;have := Nat.cast_nonneg (α:=ℝ) (2*D.trimCost+1);linarith
    obtain ⟨N,hN⟩ := exists_nat_gt (p+1+1+1)
    have hq : 2 ≤ p+1 := by linarith
    have hU : 2 ≤ p+1+1 := by linarith
    filter_upwards [h.accepts (q:=p+1) t hU (le_add_of_nonneg_right (a:=H) two_pos.le)
      (lt_add_one _) hN.le,EdgeTest.eventually h.context hU hm H] with A hA hE
    filter_upwards [hA,eventually_ge_atTop N] with d hd hNd
    filter_upwards [hd] with k hk β m hM a ha φ hφ
    obtain ⟨ht,hx⟩ := hk ha hφ
    have hj' := ((h.carrier (H+2)).fromPilot (hφ (H+2)) ha).2 (d+2)
    obtain ⟨ε,T,hT,hw⟩ := hx.voyage le_rfl hq (lt_add_one _) (lt_add_one _) hj' (lt_add_one (-H))
    have he := hE T (ha.congr' ((seam_anchors hw.site).mono fun _ hx => hx.symm)) hw.outward
    have hz := (hφ (H+2)).end_limit (L:=L) (bg:=bg) (a:=a) (h.ready.analytic (L:=L) (bg:=bg))
    rw [h.ready.value] at hz
    exact hw.bounds.coverage_of_traversal hw.site ht hB hw.back hp (lt_add_one _)
      ((by linarith : p ≤ (N:ℝ)).trans (Nat.cast_le.mpr hNd)) hc
      (hw.traversal hm (hφ _) h.ready.analytic hj) hw.side (he.error hw.side)
      (hh.tendsto.comp (hz.mono_left (hw.site.late hw.back)))
      (.of_forall fun x => (T.stage_mono (Nat.le_succ _) x).trans (back_stage le_rfl hT x))
  filter_upwards [PanelGate.gate_of_late (l:=l) hv] with u hu F hF
  obtain ⟨k,⟨φ,hM,hφ,he,_⟩,ha⟩ := hF
  rw [he]
  exact hu _ _ _ _ _ F.H.low ha _ hφ
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.VoyageLimits
section -- module Hilbert16.Flags.Intrinsic.ForwardLimits
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)}
    (h : Readiness L bg y P g M) {t : PanelGate l}
public def OutTests (Q₀ : L.Outward bg y) (D : Tree n ((ι→ℂ)) (n+1)) (A B U : ℝ) (V : Set α) :=
  ∀ {β : Type} {m : Filter β} {p : ℝ} {r : Option ℝ}
    (T : L.Moving m A B U p r) {W : Fin (n+1) → β × ℂ → ℂ} {X : ℕ → β × ℂ → Point n ((ι→ℂ))},
    (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest Q₀ W X → T.EdgeDecay W X 0 D le_rfl
variable (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y)) (hh : ContinuousAt D.centerValue (lift y))
    (hf : ((rawTriple L bg y P g (P.ordinary L bg)).register t).panel.Fits J D) {V : Set α}
include h hj hh hf
lemma Readiness.fixed_complete {F : TestPath.FixedSet L bg y}
    (hw : F ∈ ((rawGate L bg y P g (P.ordinary L bg))).individuals t) (ha : F.a ∈ V) (he : OutTests (Outward.together (GateRegister.samples (rawGate L bg y P g (P.ordinary L bg)) t) (GateRegister.individuals (rawGate L bg y P g (P.ordinary L bg)) t) (GateTriple.groups (rawTriple L bg y P g (P.ordinary L bg)) t)) D F.A F.B F.U V) : F.Complete D J (D.centerValue (lift y)) := by
  have hg := hw
  obtain ⟨d,k,hk,_,_⟩ := hg
  obtain ⟨u⟩ := GeneratesRay.arrives hk
  obtain ⟨φ,_,_,_,_,hp⟩ := hk.2.2
  have ho := F.outward (S:=((rawGate L bg y P g (P.ordinary L bg))).samples t) hw hp.side hk.2.1.1
  have hd := he F.T.moving (.of_forall fun _ => ha) (ho.extend (Outward.together_left _ _ _))
  obtain ⟨hs,hg⟩ := F.accepted hw
  have hv : F.T.moving.Visits F.phases F.inputs (((rawGate L bg y P g (P.ordinary L bg))).register t).panel J :=
    Moving.visit F.hc F.hA F.hU _ hp.similar (u.ends h.ready hj) hp.restore hp.track hp.trial
      (fun i => .inl (hs i)) (fun i => ⟨.inl (.inl (hg i)),i,rfl,false,(hp.trial i).narrow_single F.hc F.hU⟩)
  have hi : F.T.moving.TravelsIndividually F.phases F.inputs (((rawGate L bg y P g (P.ordinary L bg))).register t).panel J := by
    refine .of_forall fun _ => ⟨0,?_⟩
    rw [Moving.delay_zero]
    exact hv
  refine ⟨hv.traversal hi hp.weight (u.ground (.of_forall fun _ => rfl)) ((((rawTriple L bg y P g (P.ordinary L bg))).pair t).fits hf),
    hp.side,hd.error hp.side,u.limit h.ready hh⟩
lemma Readiness.batch_limited {F : L.RaySet bg y} {d k q v : ℕ}
    (hk : GeneratesBatch L bg y P g (P.ordinary L bg) d k F) (hen : t.Enables F.A F.B F.U d k)
    (ha : F.a ∈ t.anchors F.A F.B F.U) (hq : t.predictor F.A F.B F.U ≤ q) (hv : q+2*D.trimCost ≤ v)
    (hc : D.Cleared J 0) (hw : F.a ∈ V) (he : OutTests (Outward.together (GateRegister.samples (rawGate L bg y P g (P.ordinary L bg)) t) (GateRegister.individuals (rawGate L bg y P g (P.ordinary L bg)) t) (GateTriple.groups (rawTriple L bg y P g (P.ordinary L bg)) t)) D F.A F.B F.U V) : (F.delay v).Limited D (D.centerValue (lift y)) := by
  let A := F.delay q
  have hA : A ∈ ((rawTriple L bg y P g (P.ordinary L bg))).groups t := ⟨F,d,k,q,hk,hen,ha,hq,rfl⟩
  obtain ⟨u⟩ := GeneratesBatch.arrives hk q
  have hp := A.tests
  have ht := Moving.visit A.hc A.hA A.hU (RaySet.register (((rawTriple L bg y P g (P.ordinary L bg))).groups t)) hp.similar (u.ends h.ready hj)
    hp.restore hp.track hp.trial (A.accepted hA).1 (A.accepted hA).2
  have hout := (A.outward hA).extend (Outward.together_right (((rawGate L bg y P g (P.ordinary L bg))).samples t) (((rawGate L bg y P g (P.ordinary L bg))).individuals t) _)
  have hd := he A.T (A.same.mono fun _ hx => hx.symm ▸ hw) hout
  obtain ⟨u₀⟩ := GeneratesBatch.arrives hk 0
  rw [Moving.delay_zero] at u₀
  have hi := hk.2.2.2 t hen ha J (u₀.ends h.ready hj)
  have hb := (((rawTriple L bg y P g (P.ordinary L bg))).batch t).fits hf
  have htr : A.T.Traversal A.W A.X J D := by
    refine ⟨hf.legal,ht.travel hb le_rfl,ht.ends,ht.phase,hp.weight,?_,u.ground A.same⟩
    filter_upwards [hi] with a hi
    obtain ⟨w,hw⟩ := hi
    obtain ⟨K,hK,he⟩ := hw.ends
    exact (F.T.D a).selections_delayed w _ (fun p z => F.X p (a,z)) hf.legal
      (hw.travel ((((rawTriple L bg y P g (P.ordinary L bg))).pair t).fits hf) le_rfl) hK he hw.phase
  exact F.delay_limited hv hc htr hp.side (hd.error hp.side) (u.limit h.ready hh)
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.ForwardLimits
section -- module Hilbert16.Flags.Intrinsic.RealAxisLimit
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)}
    (h : Readiness L bg y P g M) {t : PanelGate l}
include h
theorem Readiness.real_limit (hc : D.Cleared J 0) (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y))
    (hh : AnalyticAt ℂ D.centerValue (lift y)) (hf : (((rawTriple L bg y P g (P.ordinary L bg))).register t).panel.Fits J D)
    (hu : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x) :
    Tendsto D.root (axisFilter L bg g y) (𝓝 (D.centerValue (lift y))) := by
  have hr := (((rawTriple L bg y P g (P.ordinary L bg))).pair t).fits hf
  have hv := (h.packet.adequate t).opens
  have hp : AnalyticAt ℂ (D.centerValue ∘ (P.ordinary L bg)) (lift y) := hh.comp_of_eq h.ready.analytic h.ready.value
  unfold axisFilter
  refine tendsto_iSup.mpr fun B => tendsto_map'_iff.mpr ?_
  have hx : Tendsto (axisPoint L bg g) (moving l B ×ˢ 𝓝 y) (axisFilter L bg g y) := le_iSup (fun B : ℝ =>
    map (axisPoint L bg g) (moving l B ×ˢ 𝓝 y)) B
  have ha := (h.carrier B).charts.analytic (h.hol hx hu)
  have ht : ∀ N : ℕ,∃ d ≥ N,Traces L B y (field L bg g D) (D.centerValue ∘ (P.ordinary L bg)) d := by
    intro N
    obtain ⟨R₀,hR,U,q,hU,hq,he,hw⟩ := hv (back B D)
    obtain ⟨A,⟨M',B',p,r,k,n',hB,hp',ht⟩,hw⟩ := (hw.and_eventually (EdgeTest.eventually h.context hU hr R₀)).exists
    exact ⟨N,le_rfl,ht.test (h.carrier B') h.ready.analytic hj hB hq he hp' hr hc hR hw (.of_forall fun _ => .rfl) N⟩
  have hs := Observes.value (Traces.measured ht ha hp 0).both.1
  rw [comp_apply,h.ready.value] at hs
  exact hs
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.RealAxisLimit
section -- module Hilbert16.Flags.Intrinsic.ProfileLimits
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
variable [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)}
    (h : Readiness L bg y P g M) {t : PanelGate l}
include h
theorem Readiness.limits (hc : D.Cleared J 0) (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y))
    (hh : ContinuousAt D.centerValue (lift y)) (hf : (((rawTriple L bg y P g (P.ordinary L bg))).register t).panel.Fits J D) :
    ∀ᶠ u in atTop,(((rawTriple L bg y P g (P.ordinary L bg))).register u).Limits D (D.centerValue (lift y)) := by
  have ho (B U : ℝ) (hu : 2 ≤ U) : ∀ᶠ A in atTop,∃ V ∈ l,OutTests (Outward.together (GateRegister.samples (rawGate L bg y P g (P.ordinary L bg)) t) (GateRegister.individuals (rawGate L bg y P g (P.ordinary L bg)) t) (GateTriple.groups (rawTriple L bg y P g (P.ordinary L bg)) t)) D A B U V :=
    Outward.common_decay h.context hu hf le_rfl B
  let w : PanelGate l := {t with predictor := fun A B U => t.predictor A B U+2*D.trimCost}
  filter_upwards [h.moving_limits hc hj hh hf,PanelGate.gate_with_anchors ho,eventually_ge_atTop t,
    eventually_ge_atTop w] with u hs he hu hw
  refine Outward.triple_limits hc ?_ ?_ hs (fun _ ⟨k,hk,_⟩ => Generates.ends hk hj)
    (fun _ ⟨k,hk,_⟩ => Generates.limit hk h.ready hh)
  · intro F hF
    have ht := ((rawGate L bg y P g (P.ordinary L bg))).individuals_anti hu hF
    obtain ⟨d,k,_,hg,ha⟩ := hF
    obtain ⟨V,_,hv,ht'⟩ := he _ _ _ F.hU hg.1
    exact h.fixed_complete hj hh hf ht (hv ha) ht'
  rintro _ ⟨F,d,k,v,hF,hg,ha,hv,rfl⟩
  obtain ⟨V,_,hz,ht⟩ := he _ _ _ F.hU hg.1
  exact h.batch_limited hj hh hf hF (hg.weaken hu) (hu.2.2.2 _ _ _ ha) le_rfl
      ((hw.2.1 _ _ _).trans hv) hc (hz ha) ht
theorem Readiness.controls (hc : D.Cleared J 0) (hj : (P.ordinary L bg) ⁻¹' J ∈ 𝓝 (lift y))
    (hf : (((rawTriple L bg y P g (P.ordinary L bg))).register t).panel.Fits J D)
    (hu : ∀ᶠ x in axisFilter L bg g y,AnalyticAt ℂ D.root x) :
    Tendsto D.root (axisFilter L bg g y) (𝓝 (D.centerValue (lift y))) ∧ ∀ S ∈ 𝓝 (D.centerValue (lift y)),∀ᶠ u in atTop,
      (((rawTriple L bg y P g (P.ordinary L bg))).register u).EndsIn J ∧ (((rawTriple L bg y P g (P.ordinary L bg))).register u).Excludes D ∧ (((rawTriple L bg y P g (P.ordinary L bg))).register u).Inside S D := by
  have hx : lift y ∈ J := (h.ready.value (L:=L) (bg:=bg)) ▸ (show (P.ordinary L bg) (lift y) ∈ J from mem_of_mem_nhds (s:=(P.ordinary L bg) ⁻¹' J) hj)
  have hh : AnalyticAt ℂ D.centerValue (lift y) := by
    rw [Tree.center_array]
    exact hf.legal.analytic_array _ _ hx
  refine ⟨h.real_limit hc hj hh hf hu,fun S hS => ?_⟩
  filter_upwards [h.limits hc hj hh.continuousAt hf] with u hU
  exact ⟨h.ends u hj,hU.excludes le_rfl,hU.inside le_rfl hS⟩
end Hilbert16.Flags.RealProfile
end
end -- module Hilbert16.Flags.Intrinsic.ProfileLimits
section -- module Hilbert16.Flags.Intrinsic.RecordControls
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate D.swell}
namespace Folio
variable (h : G.AxisGeometry D.wide bg y P g C view s)
  (hr : RealProfile.Readiness D.wide bg y P g M)
include h hr
lemma record_cut (hv : ((record h hr)).Fits V) (ho : O ∈ 𝓝 (incline B.Y B.b)) (hc : V.Cleared ((C.embed (D.wide) bg y) '' O) 0) :
    ∃ t : PanelGate D.swell,∃ K : Set ((ι→ℂ)),(P.ordinary (D.wide) bg) ⁻¹' K ∈ 𝓝 (Complexify.lift y) ∧ V.Cleared K 0 ∧
      (((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).register t).panel.Fits K V ∧ AnalyticAt ℂ V.centerValue (Complexify.lift y) := by
  obtain ⟨E,hE,hV⟩ := hv.legal
  change V.Legal ((C.embed (D.wide) bg y) '' E) at hV
  obtain ⟨t,ht⟩ := record_checked h hr hv
  let K := (C.embed (D.wide) bg y) '' (E ∩ O)
  have hk : (P.ordinary (D.wide) bg) ⁻¹' K ∈ 𝓝 (Complexify.lift y) := C.domain hr.ready (h.center.symm ▸ inter_mem hE ho)
  have hm : V.Legal K := hV.restrict (image_mono inter_subset_left)
  have hh : Complexify.lift y ∈ K := (hr.ready.value (L:=(D.wide)) (bg:=bg)) ▸
    (show (P.ordinary (D.wide) bg) (Complexify.lift y) ∈ K from mem_of_mem_nhds (s:=(P.ordinary (D.wide) bg) ⁻¹' K) hk)
  refine ⟨t,K,hk,hc.mono (image_mono inter_subset_right),⟨hm,ht⟩,?_⟩
  rw [Tree.center_array]
  exact hm.analytic_array _ _ hh
theorem record_controls : ((record h hr)).Controls := by
  intro V O hv ho hc S hS
  obtain ⟨t,K,hk,hc,hf,ha⟩ := record_cut h hr hv ho hc
  rw [record_center] at hS
  have hJ := C.domain (L:=(D.wide)) (bg:=bg) hr.ready (h.center.symm ▸ ho)
  change ∀ᶠ z : PanelGate D.swell in atTop,((((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).register z).observed hr.context).EndsIn _ ∧
    ((((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).register z).observed hr.context).Excludes V ∧ ((((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).register z).observed hr.context).Inside S V
  filter_upwards [hr.limits hc hk ha.continuousAt hf,eventually_ge_atTop t] with z hz ht
  have hw := Register.Limits.observed hr.context hz ((((RealProfile.rawTriple (D.wide) bg y P g (P.ordinary (D.wide) bg))).fewer ht).fits hf)
  exact ⟨hr.ends z hJ,hw.excludes le_rfl,hw.inside le_rfl hS⟩
theorem record_axis_limit (hv : ((record h hr)).OnAxis (RealProfile.axisFilter (D.wide) bg g y) V)
    (ho : O ∈ 𝓝 (incline B.Y B.b)) (hc : V.Cleared ((C.embed (D.wide) bg y) '' O) 0) :
    Tendsto V.root (RealProfile.axisFilter (D.wide) bg g y) (𝓝 (V.centerValue ((record h hr)).center)) := by
  obtain ⟨t,K,hk,hc,hf,ha⟩ := record_cut h hr hv.1 ho hc
  rw [record_center]
  exact hr.real_limit hc hk ha hf hv.2
theorem record_axisTests (hs : s = RealProfile.axisFilter (D.wide) bg g y) : ((record h hr)).AxisTests s := by
  subst s
  exact ⟨fun hv he => record_real h hr hv he,fun hv ho hc =>
    ⟨record_axis_limit h hr hv ho hc,record_controls h hr hv.1 ho hc⟩⟩
end Folio
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.RecordControls
section -- module Hilbert16.Flags.Intrinsic.RecordSymmetry
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile.Columns
open Complexify
variable {ι : Type} {n : ℕ} {P : Profile n ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (C : P.Columns E)
private lemma star_lift {κ : Type} (v : κ→ℝ) : star (lift v)=lift v :=
  funext fun _ => Complex.conj_ofReal _
lemma star_inc (v : ComplexSpace E) : C.inc (star v) = star (C.inc v) := by
  have ha (x : Fin (Module.finrank ℝ E) → ℝ) : star (C.inc (lift x))=C.inc (lift x) := by
    obtain ⟨w,rfl⟩ := (realCoords E).surjective x
    change star (C.inc (incline E w))=C.inc (incline E w)
    rw [← C.real w,star_lift]
  have he : v=lift (Complex.re ∘ v)+Complex.I • lift (Complex.im ∘ v) := by
    funext i
    change v i = ((v i).re:ℂ) + Complex.I*((v i).im:ℂ)
    rw [mul_comm,Complex.re_add_im]
  rw [he,star_add,star_smul,star_lift,star_lift,map_add,map_smul,map_add,map_smul,star_add,star_smul,ha,ha]
lemma star_window (y : ι→ℝ) (v : ComplexSpace E) : C.window y (star v)=star (C.window y v) := by
  obtain ⟨w,hw⟩ := C.reality y
  have hh : star (C.prj (lift y))=C.prj (lift y) := by rw [hw]; exact star_lift (realCoords E w)
  rw [window,window,star_add,star_lift,← C.star_inc,star_sub,hh]
end Hilbert16.Flags.Layout.Profile.Columns
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
variable (h : Readiness L bg y P g M)
include h
lemma Readiness.axis_real : ∀ᶠ x in axisFilter L bg g y,star x=x := by
  refine eventually_iSup.mpr fun B => ?_
  change ∀ᶠ x in moving l B ×ˢ 𝓝 y,star (axisPoint L bg g x)=axisPoint L bg g x
  have hd := (h.carrier B).states 0
  filter_upwards [hd.center.eventually h.context.symm,eventually_all.mpr hd.field] with x hx hr
  have ht : star (output g x).2 = (output g x).2 := by
    funext j
    change star (g x.1.1 (enter (parameter x)) j)=_
    exact Complex.conj_eq_iff_im.mpr (hr j).2.self_of_nhds
  have he := L.joint_mirror bg x.1.1 (z:=(x.1.2:ℂ)) hx
  change L.jointPoint bg x.1.1 (star (x.1.2:ℂ),star (output g x).2) = star (axisPoint L bg g x) at he
  rw [ht,show star (x.1.2:ℂ)=(x.1.2:ℂ) from Complex.conj_ofReal _] at he
  exact he.symm
lemma Readiness.axis_star : Tendsto star (axisFilter L bg g y) (axisFilter L bg g y) :=
  tendsto_id.congr' (h.axis_real.mono fun _ hx => hx.symm)
end Hilbert16.Flags.RealProfile
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate D.swell}
namespace Folio
variable (h : G.AxisGeometry D.wide bg y P g C view s)
  (hr : RealProfile.Readiness D.wide bg y P g M)
include h hr
theorem record_mirrored (hs : s=RealProfile.axisFilter (D.wide) bg g y) : (record h hr).Mirrored := by
  subst s
  refine ⟨?_,(h.reaches.eventually hr.axis_real).filter_mono B.nearby_le_blurred,
    .of_forall fun t => Register.Mirrored.observed hr.context (hr.mirrored t) (RealProfile.rawTriple_linked t)⟩
  have ht := (C.window_analytic y (incline B.Y B.b)).continuousAt.tendsto
  rw [show C.window y (incline B.Y B.b) = Complexify.lift y by rw [←h.center,C.window_center]] at ht
  filter_upwards [ht.eventually hr.symm] with x hx
  change (P.ordinary (D.wide) bg) (C.window y (star x))=star ((P.ordinary (D.wide) bg) (C.window y x))
  rw [C.star_window,hx]
end Folio
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.RecordSymmetry
section -- module Hilbert16.Flags.Intrinsic.AxisOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  {P : G.Folio ι} {s : Filter (Point D.n (ι→ℂ))}
  {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar}
theorem AxisTests.operates (h : P.AxisTests s) : (P.axisRing s).Operates := by
  classical
  intro I _ F b g hf ht hg
  choose U hu hd he hv hl hi using fun i => h.bounded (hf i) (tendsto_pi_nhds.mp (ht.mono_left B.ranges_le_nearby) i)
  obtain ⟨V,hV,hv'⟩ := Complexify.exists_local hg
  refine ⟨Tree.operation U hd V,⟨Fits.operation (fun i => (hu i).1) hd hv hi hV,?_⟩,?_⟩
  · rw [Tree.operation_root]
    have hb : Tendsto (fun x i => (U i).root x) s (𝓝 (Complexify.lift b)) := tendsto_pi_nhds.mpr hl
    filter_upwards [eventually_all.mpr fun i => (hu i).2,hb.eventually hV.eventually_analyticAt] with x hx hy
    exact hy.comp_of_eq (AnalyticAt.pi hx) rfl
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually hv'] with w hw hh
  exact (congrArg V (funext hw)).trans hh
lemma OnAxis.reflectMix (hu : P.OnAxis s U) (hm : P.Mirrored) (hs : Tendsto star s s) (a b : ℂ) :
    P.OnAxis s (U.reflectMix a b) := by
  refine ⟨hu.1.reflectMix hm a b,?_⟩
  rw [Tree.reflectMix_root]
  filter_upwards [hu.2,hs.eventually hu.2] with x hx hy
  exact (analyticAt_const.mul hx).add (analyticAt_const.mul (Complexify.analytic_star hy))
theorem AxisTests.pilot (h : P.AxisTests s) (hm : P.Mirrored) (hs : Tendsto star s s)
    (hf : f ∈ (P.axisRing s).ring) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.OnAxis s U ∧ U.Clean ∧ RealLayers U P.y ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      Tendsto U.root s (𝓝 (c:ℂ)) ∧ ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨V,hv,hd,he,_,_,_⟩ := h.bounded hf ht
  have hu : P.OnAxis s V.pilot := hv.reflectMix hm hs _ _
  have hr := hm.read he
  obtain ⟨O,ho⟩ := h.real hu hr
  have he := ho.value ht
  have hh := h.controls hu ho.radial.near (ho.trim (Box.bounded_of_limit ht))
  rw [he] at hh
  exact ⟨V.pilot,hu,hd.reflectMix _ _,V.pilot_layers _,hr,he,hh.1,
    fun S hs => (hh.2 S hs).mono fun _ ht => ht.2.2⟩
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.AxisOperation
section -- module Hilbert16.Flags.Intrinsic.Jetted
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
public structure Jetted (J : Set Y) (U : Tree n Y (n+1)) : Prop where
  signed : L.Development bg J U
  frozen : ∃ k M,L.FreezingSinceTree k M bg J U le_rfl
variable {L bg} {J K : Set Y} {U V : Tree n Y (n+1)}
lemma JetResolved.jetted (h : L.JetResolved bg J U) : L.Jetted bg J U := ⟨h.signed,h.frozen⟩
lemma Jetted.restrict (h : L.Jetted bg J U) (hk : K ⊆ J) : L.Jetted bg K U :=
  ⟨h.signed.restrict hk,by obtain ⟨k,M,h⟩ := h.frozen;exact ⟨k,M,h.restrict hk⟩⟩
lemma Jetted.atom [IsScalarTower ℝ ℂ Y] (e : Exponent (n+1)) {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) :
    L.Jetted bg J (Tree.atom le_rfl e g) :=
  ⟨Development.atom _ hg,0,1,(FreezingOnTree.atom one_pos _ _ hg).since 0⟩
lemma Jetted.common (h : L.Jetted bg J U) (g : L.Jetted bg J V) :
    ∃ k M,L.FreezingSinceTree k M bg J U le_rfl ∧ L.FreezingSinceTree k M bg J V le_rfl := by
  obtain ⟨k,M,h⟩ := h.frozen
  obtain ⟨d,A,g⟩ := g.frozen
  exact ⟨max k d,max M A,(h.later (le_max_left ..)).larger (le_max_left ..),
    (g.later (le_max_right ..)).larger (le_max_right ..)⟩
lemma Jetted.plus (h : L.Jetted bg J U) (g : L.Jetted bg J V) : L.Jetted bg J (U.plus V) := by
  obtain ⟨k,M,hu,hv⟩ := h.common g
  exact ⟨h.signed.plus g.signed,k,M,hu.plus hv⟩
lemma Jetted.product (h : L.Jetted bg J U) (g : L.Jetted bg J V) : L.Jetted bg J (U.product V) := by
  obtain ⟨k,M,hu,hv⟩ := h.common g
  exact ⟨h.signed.product g.signed,k,M,hu.product hv⟩
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer Complexify
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
  {F H : B.X × B.Y → ℂ} {f : B.Scalar}
public def JetPresented (F : B.X × B.Y → ℂ) := ∃ (U : Tree D.n (ComplexSpace B.Y) (D.n+1)) (J : Set (ComplexSpace B.Y)),
  J ∈ 𝓝 (incline B.Y B.b) ∧ D.M.Jetted bg J U ∧ U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] F
lemma jetPresented_atom (e : Exponent (D.n+1)) {a : ComplexSpace B.Y → ℂ} (ha : AnalyticAt ℂ a (incline B.Y B.b))
    (he : ∀ᶠ w in B.nearby, a (incline B.Y w.2) = F w) :
    G.JetPresented bg ((Complex.ofReal ∘ G.W.monomial e) * F) := by
  have hu : AnalyticOnNhd ℂ a {y | AnalyticAt ℂ a y} := fun _ h => h
  refine ⟨Tree.atom le_rfl e a,_,ha.eventually_analyticAt,Jetted.atom _ hu,?_⟩
  filter_upwards [he] with w he
  rw [comp_apply,Tree.atom_root,Tree.atomFn,point_character]
  exact congrArg (_ * ·) he
lemma jetPresented_const (c : ℂ) : G.JetPresented bg (fun _ => c) := by
  have hh := G.jetPresented_atom bg 0 (a:=fun _ => c) (F:=fun _ => c) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  simpa [Scales.one,Pi.mul_def] using hh
lemma jetPresented_monomial (e : Exponent (D.n+1)) : G.JetPresented bg (Complex.ofReal ∘ G.W.monomial e) := by
  have hh := G.jetPresented_atom bg e (a:=fun _ => 1) (F:=1) analyticAt_const (Eventually.of_forall fun _ => rfl)
  rwa [mul_one] at hh
variable {G bg}
namespace JetPresented
lemma presented (hf : G.JetPresented bg (Complex.ofReal ∘ f)) : f ∈ (G.presented bg).ring := by
  obtain ⟨U,J,hj,hu,hf⟩ := hf
  exact ⟨U,J,hj,hu.signed,hf⟩
lemma congr (hf : G.JetPresented bg F) (he : F =ᶠ[B.nearby] H) : G.JetPresented bg H := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  exact ⟨U,J,hj,hd,hf.trans he⟩
lemma add (hf : G.JetPresented bg F) (hg : G.JetPresented bg H) : G.JetPresented bg (F+H) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.plus V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).plus (he.restrict inter_subset_right),?_⟩
  rw [Tree.plus_root]
  exact hf.add hg
lemma mul (hf : G.JetPresented bg F) (hg : G.JetPresented bg H) : G.JetPresented bg (F*H) := by
  obtain ⟨U,J,hj,hd,hf⟩ := hf
  obtain ⟨V,K,hk,he,hg⟩ := hg
  refine ⟨U.product V,J∩K,inter_mem hj hk,(hd.restrict inter_subset_left).product (he.restrict inter_subset_right),?_⟩
  rw [Tree.product_root]
  exact hf.mul hg
end JetPresented
public def jetPresented (G : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : B.GermRing where
  ring :=
    { carrier := {f | G.JetPresented bg (Complex.ofReal ∘ f)}
      zero_mem' := G.jetPresented_const _ 0
      one_mem' := G.jetPresented_const _ 1
      neg_mem' := fun hf => ((G.jetPresented_const bg (-1)).mul hf).congr (Eventually.of_forall fun _ => by simp)
      add_mem' := fun hf hg => (JetPresented.add hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_add ..).symm)
      mul_mem' := fun hf hg => (JetPresented.mul hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_mul ..).symm) }
  germ := fun hf he => JetPresented.congr hf (he.fun_comp Complex.ofReal)
  constants := fun c => G.jetPresented_const _ c
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Jetted
section -- module Hilbert16.Flags.Intrinsic.JetArithmetic
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {f : B.Scalar}
section
variable (p : G.Probe (incline B.Y) bg Prod.snd)
include p
theorem Probe.jet_trim (hf : f ∈ (G.jetPresented bg).ring) (hb : B.BoundedValues f) :
    ∃ U, D.M.LocalJetResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f := by
  obtain ⟨U,J,hj,⟨hu,k,M,hf⟩,he⟩ := hf
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := Metric.ball_mem_nhds (incline B.Y B.b) hr
  have ht := hu.restrict hj
  have hv := p.negative_development hk (convex_ball _ _).isPreconnected ht he hb
  classical
  let a := incline B.Y B.b
  let K := Metric.ball a r
  let g := fun y : ComplexSpace B.Y => if y ∈ K then y else a
  have hK (y) (hy : y ∈ K) : g y = y := if_pos hy
  have hg (y) : g y ∈ K := by
    by_cases hy : y ∈ K
    · rwa [hK y hy]
    rw [show g y = a from if_neg hy]; exact Metric.mem_ball_self hr
  have ha : AnalyticOnNhd ℂ g K := fun y hy =>
    analyticAt_id.congr ((Metric.isOpen_ball.eventually_mem hy).mono fun x hx => (hK x hx).symm)
  have hu := (ht.trim hv).mapOrd ha (fun x _ => hg x)
  have hu' : D.M.Development bg K (U.trim.mapOrd g) :=
    hu.change (fun x hx i _ => congrArg (bg i) (hK x hx))
  have hu'' : D.M.FreezingSinceTree k M bg K (U.trim.mapOrd g) le_rfl :=
    ((hf.restrict hj).trim.mapOrd ha (fun x _ => hg x)).change fun y hy =>
      (Metric.isOpen_ball.eventually_mem hy).mono fun x hx i _ => congrArg (bg i) (hK x hx)
  refine ⟨U.trim.mapOrd g,⟨_,hk,hu',hv.trim_clean hg,k,M,hu''⟩,?_⟩
  rw [Tree.mapOrd_root,Tree.trim_root]
  have hp := ((incline B.Y).continuous.continuousAt.tendsto.comp p.limit.self_of_nhds).eventually hk
  filter_upwards [hp,he] with w hw he
  have hh : Prod.map id g (G.pointAt (incline B.Y) Prod.snd w) = G.pointAt (incline B.Y) Prod.snd w :=
    Prod.ext rfl (hK _ hw)
  exact (congrArg U.root hh).trans he
end
variable (h : G.Probe (incline B.Y) bg Prod.snd)
include h
lemma Probe.jet_finite {c : ℝ} (hf : f ∈ (G.jetPresented bg).ring) (ht : Tendsto f B.nearby (𝓝 c)) :
    ∃ U, D.M.LocalJetResolved bg (incline B.Y B.b) U ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f ∧ U.centerValue (incline B.Y B.b) = c := by
  obtain ⟨U,hu,he⟩ := h.jet_trim hf (Box.bounded_of_limit (ht.mono_left B.ranges_le_nearby))
  have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
  exact ⟨U,hu,he,tendsto_nhds_unique ((hu.core.at_base.2.2.comp h.interior).congr' he)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)⟩
theorem Probe.jet_operates : (G.jetPresented bg).Operates := by
  classical
  intro I _ F b s hf ht hs
  choose U hu he hc using fun i => h.jet_finite (hf i) (tendsto_pi_nhds.mp ht i)
  obtain ⟨V,hv,he'⟩ := Complexify.exists_local hs
  have hm : Tree.tipFeed U (incline B.Y B.b) = Complexify.lift b := by
    rw [Tree.center_feed]
    exact funext hc
  have hd := LocalJetResolved.operation hu (hm.symm ▸ hv)
  refine ⟨_,_,hd.choose_spec.1,hd.choose_spec.2.jetted,?_⟩
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually he'] with w hw hh
  exact (congrArg V (funext hw)).trans hh
lemma Probe.jet_ordinary {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) :
    g ∘ Prod.snd ∈ (G.jetPresented bg).ring := by
  obtain ⟨V,hv,he⟩ := extend_local hg
  have hh := G.jetPresented_atom bg 0 (F:=Complex.ofReal ∘ g ∘ Prod.snd) hv (h.limit.self_of_nhds.eventually he)
  simpa [jetPresented,Scales.one,Pi.mul_def] using hh
theorem Probe.jet_composition [Fintype I] {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ (G.jetPresented bg).ring := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply h.jet_operates (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := h.jet_ordinary (p₁.analyticAt _)
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ (G.jetPresented bg).ring :=
    h.jet_operates (fun i => G.jetPresented_monomial _ (s i)) (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine (G.jetPresented bg).germ ((G.jetPresented bg).ring.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp
theorem Probe.jet_regular (hf : G.W.Regular f) : f ∈ (G.jetPresented bg).ring := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine (G.jetPresented bg).germ ?_ he
  rw [Scales.generated_eq_sum]
  exact (G.jetPresented bg).ring.sum_mem (fun i _ => (G.jetPresented bg).ring.mul_mem
    (G.jetPresented_monomial _ _) (h.jet_composition A.pos (ht i)))
omit h in
theorem InitialValue.jetted {F} (hF : G.InitialValue bg F) (hg : G.Linked bg) : G.JetPresented bg F := by
  induction hF with
  | input h =>
    obtain ⟨U,⟨J,hj,hu⟩,he,_⟩ := h.germ
    exact ⟨U,J,hj,hu.jetted,hg.probe.interior.eventually he⟩
  | constant c => exact G.jetPresented_const bg c
  | ordinary hf => exact hg.probe.jet_regular hf
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | congr _ he ih => exact ih.congr he
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.JetArithmetic
section -- module Hilbert16.Flags.RuleDomains
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.SameRule
open Transfer
variable {α β Y : Type} {l k : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p M : ℝ} {m : Filter β}
  (P : L.TestPath a b A B U p) (T : L.Moving m A B U p) (i : Fin (n+1)) (δ : ℝ)
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
include h
lemma path_cosine : L.cosine = G.cosine := by unfold Layout.cosine;rw [h.path]
lemma inner : L.innerLevel = G.innerLevel := by
  unfold Layout.innerLevel Layout.goodLevel Layout.phase
  rw [h.path,h.rate]
lemma good_collar : L.goodCollar = G.goodCollar := by
  unfold Layout.goodCollar;rw [h.path_cosine,h.rate,h.path]
lemma junction_weight : L.junctionWeight = G.junctionWeight := by unfold Layout.junctionWeight;rw [h.realPath,h.rate]
lemma cutoff_weight : L.cutoffWeight = G.cutoffWeight := by unfold Layout.cutoffWeight;rw [h.path]
lemma test_margin : (h.test P).margin = P.margin := by unfold TestPath.margin;rw [h.path_cosine,h.rate]
lemma test_zone : (h.test P).zone i = P.zone i := by rw [TestPath.zone_eq,TestPath.zone_eq,h.level]
lemma test_sector : (h.test P).sector = P.sector := by unfold TestPath.sector;rw [h.sector]
lemma domain_zone : ((h.moving T)).zone = T.zone := funext fun i => funext fun x => h.test_zone (T.D x) i
lemma domain_core : ((h.moving T)).core = T.core := by
  unfold Moving.core TestPath.core
  rw [h.inner];rfl
lemma domain_collar : ((h.moving T)).collar = T.collar := by unfold Moving.collar;rw [h.good_collar];rfl
lemma domain_active : ((h.moving T)).active = T.active := by unfold Moving.active;rw [h.domain_zone,h.domain_core]
lemma domain_points : ((h.moving T)).points = T.points := rfl
lemma domain_narrow : ((h.moving T)).narrow i q = T.narrow i q := by
  ext s
  change (∀ᶠ ε in 𝓝[>] (0:ℝ),s ∈ ((h.moving T)).points q (((h.moving T)).collar i ε)) ↔ _
  rw [h.domain_points,h.domain_collar]
  rfl
lemma domain_flank : ((h.moving T)).flank i q = T.flank i q := by
  ext s
  change (∃ ε>0,∀ᶠ x in ((h.moving T)).points q (((h.moving T)).zone i),(h.test (T.D x.1)).margin i x.2 < ε → x∈s) ↔ _
  simp only [domain_points,domain_zone,test_margin]
  rfl
lemma path_Z : ((h.moving T)).Z = T.Z := by unfold Moving.Z TestPath.Z;rw [h.path];rfl
lemma path_re : ((h.moving T)).re = T.re := by unfold Moving.re;rw [h.path_Z]
lemma path_point : ((h.moving T)).point ord = T.point ord := by unfold Moving.point;rw [h.path_Z]
lemma moving_delay : ((h.moving T)).delay q = h.moving (T.delay q) := rfl
end Hilbert16.Flags.Layout.SameRule
end
end -- module Hilbert16.Flags.RuleDomains
section -- module Hilbert16.Flags.RuleCosts
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.SameRule
open Transfer
variable {α β Y : Type} {l k : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p M : ℝ} {m : Filter β}
  (P : L.TestPath a b A B U p) (T : L.Moving m A B U p) (i : Fin (n+1)) (δ : ℝ)
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
include h
lemma cost_back {z : ℂ} {W : ℝ} (ha : (h.test P).Allowed i δ z W) : P.Allowed i δ z W := by
  cases ha with
  | junction r ha hb hc =>
    rw [h.test_sector P] at hb
    rw [h.test_margin P] at hc
    rw [← h.junction_weight]
    exact .junction r ha hb hc
  | cutoff t r s hi ha hd hr hl hs hb hm =>
    rw [h.test_sector P] at ha
    rw [← h.dep] at hd
    rw [← h.child] at hl
    rw [← h.sideFn] at hb
    rw [h.test_margin P] at hm
    rw [← h.cutoff_weight]
    exact .cutoff t r s hi ha hd hr hl hs hb hm
lemma near_row {F : β × ℂ → ℂ} (ht : ((h.moving T)).NearRow i F) : T.NearRow i F := by
  filter_upwards [ht] with δ hδ
  obtain ⟨⟨ha,hb,ε,he,r,hr,hc⟩,ho⟩ := hδ
  unfold Moving.Smooth at ha
  unfold Moving.PoleGrowth at hb
  unfold Moving.Growth at ho
  rw [h.domain_active,h.domain_points] at ha hb hc ho
  rw [h.path_re] at hb
  rw [h.path_Z] at ho
  refine ⟨⟨ha,hb,ε,he,r,hr,?_⟩,ho⟩
  filter_upwards [hc] with x hx
  rcases hx with hx|⟨W,hW,hv⟩
  · exact .inl hx
  exact .inr ⟨W,h.cost_back (T.D x.1) i ε hW,hv⟩
lemma eval_eq (F : Point n Y → ℂ) : ((h.moving T)).eval ord F = T.eval ord F := by
  unfold Moving.eval;rw [h.path_point]
lemma near_fits {D : Tree n Y q} {hq : q ≤ n+1} (ht : ((h.moving T)).NearFits ord D hq) :
    T.NearFits ord D hq := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨ha,hb,hc⟩ := ht
    have hr := h.near_row T _ ha
    rw [h.eval_eq] at hr
    refine ⟨hr,fun t => ih (hb t),fun d => ?_⟩
    have ht := hc d
    simp only [domain_narrow,path_re,Moving.sideError,Moving.partialSum,eval_eq,path_Z] at ht
    exact ht
end Hilbert16.Flags.Layout.SameRule
end
end -- module Hilbert16.Flags.RuleCosts
section -- module Hilbert16.Flags.RuleFilters
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.SameRule
open Transfer
variable {α β Y : Type} {l k : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p M : ℝ} {m : Filter β}
  (P : L.TestPath a b A B U p) (T : L.Moving m A B U p) (i : Fin (n+1)) (δ : ℝ)
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
include h
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma inputs (ht : T.Inputs bg J K ord) : ((h.moving T)).Inputs bg J K ord := by
  obtain ⟨hu,⟨hk,hv,ha⟩,hb,M,hM⟩ := ht
  refine ⟨hu,⟨hk,?_,?_⟩,?_,M,?_⟩
  · rw [h.domain_zone,h.domain_points];exact hv
  · rw [h.domain_zone,h.domain_points];exact ha
  · rw [h.domain_zone,h.domain_points,← h.dep];exact hb
  filter_upwards [hM] with x hx
  obtain ⟨ha,hs,hb,hr⟩ := hx
  rw [h.dep] at ha hs hb hr
  exact ⟨ha,hs,hb,hr⟩
theorem side_le : L.sideFilter bg J i ≤ G.sideFilter bg J i := by
  rintro s ⟨q,ha⟩
  refine ⟨q,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord K ht
  have hh := ha (h.moving T) (h.inputs T ht)
  rwa [h.domain_flank,h.path_point] at hh
theorem interior_le {y : Y} : L.interiorFilter bg y ≤ G.interiorFilter bg y := by
  rintro s ⟨J,hJ,q,ha⟩
  refine ⟨J,hJ,q,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord K ht
  have hh := ha (h.moving T) (h.inputs T ht)
  rwa [h.domain_core,h.domain_points,h.path_point] at hh
theorem side_tree {D : Tree n Y q} {hq : q ≤ n+1} (ht : G.SideTree bg J D hq) :
    L.SideTree bg J D hq := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun W hw hc => ?_,fun s => ih (ht.2 s)⟩
    obtain ⟨hu,hv⟩ := ht.1 W hw hc
    have he : L.sideFilter bg W (top hq) = G.sideFilter bg W (top hq) :=
      le_antisymm (h.side_le _) (h.symm.side_le _)
    rw [← he] at hu hv
    exact ⟨hu,hv⟩
end Hilbert16.Flags.Layout.SameRule
end
end -- module Hilbert16.Flags.RuleFilters
section -- module Hilbert16.Flags.RuleFreezing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.SameRule
open Transfer
variable {α β Y : Type} {l k : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p M : ℝ} {m : Filter β}
  (P : L.TestPath a b A B U p) (T : L.Moving m A B U p) (i : Fin (n+1)) (δ : ℝ)
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
include h
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {r v w : ℝ} {z : Point n Y} {F : Point n Y → ℂ} {E : RowFormula n Y}
lemma damping (hu : G.JetDamped i z r v) : L.JetDamped i z r v := by
  cases hu with
  | zero => exact .zero
  | cutoff j s hd ha hl hs hb =>
    rw [← h.dep] at hd
    rw [← h.child] at hl
    exact .cutoff j s hd ha hl hs hb
lemma frozen_at (hu : G.FrozenAt bg i F E q r w z) : L.FrozenAt bg i F E q r w z := by
  have hb : L.Balanced bg = G.Balanced bg := by unfold Balanced;rw [h.dep,h.coeff]
  exact ⟨hb.symm ▸ hu.reads,hu.smooth,hu.hol,hu.agrees,hu.growth,h.damping i hu.error⟩
lemma freezing_since (hu : G.FreezingSince q M bg J i F) : L.FreezingSince q M bg J i F := by
  obtain ⟨E,hE,ht⟩ := hu
  refine ⟨E,hE,?_⟩
  intro A hA β m _ B U p T ord K hv
  filter_upwards [ht A hA (h.moving T) (h.inputs T hv)] with e he N
  obtain ⟨r,hr,b,hb⟩ := he N
  rw [h.domain_active,h.domain_points,h.path_point] at hb
  exact ⟨r,hr,b,hb.mono fun _ hz => h.frozen_at i hz⟩
theorem freezing_tree {D : Tree n Y q} {hq : q ≤ n+1} {t : ℕ} (hu : G.FreezingSinceTree t M bg J D hq) :
    L.FreezingSinceTree t M bg J D hq := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨h.freezing_since _ hu.1,fun s => ih (hu.2 s)⟩
end Hilbert16.Flags.Layout.SameRule
end
end -- module Hilbert16.Flags.RuleFreezing
section -- module Hilbert16.Flags.RuleTargets
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.SameRule
open Transfer
variable {α β Y : Type} {l k : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p M : ℝ} {m : Filter β}
  (P : L.TestPath a b A B U p) (T : L.Moving m A B U p) (i : Fin (n+1)) (δ : ℝ)
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
include h
theorem near_tree [NormedAddCommGroup Y] [NormedSpace ℂ Y] {D : Tree n Y q} {hq : q ≤ n+1}
    (ht : G.NearTree bg J D hq) : L.NearTree bg J D hq := by
  obtain ⟨hu,t,ht⟩ := ht
  refine ⟨hu,t,?_⟩
  filter_upwards [ht] with A ha β m _ B U p T ord K hv
  have hh := ha (h.moving T) (h.inputs T hv)
  rw [h.moving_delay] at hh
  exact h.near_fits (T.delay t) hh
variable {ι : Type} [Fintype ι] {y : ι → ℝ} {E : Tree n (ι→ℂ) (n+1)} {u : ℕ}
  {F : Fin (n+1) → (ι→ℂ) → ℂ} {O : Set (ι→ℂ)}
theorem target_tree [l.NeBot] (hc : L.FreezeContext M y F) (ho : O ∈ 𝓝 (Complexify.lift y))
    (ht : G.Development F O E) (hv : G.FreezingSinceTree u A F O E le_rfl) (ha : A ≤ M) :
    L.TargetTree M y F O E le_rfl :=
  (h.near_tree ht.tree).targetTree hc ho (h.side_tree ht.side) (h.freezing_tree hv) ha
end Hilbert16.Flags.Layout.SameRule
end
end -- module Hilbert16.Flags.RuleTargets
section -- module Hilbert16.Flags.Intrinsic.JetTarget
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {F : B.X × B.Y → ℂ}
theorem JetPresented.target (h : G.JetPresented bg F) (hg : G.Linked bg) :
    ∃ M J U,J ∈ 𝓝 (incline B.Y B.b) ∧
      (∀ M' ≥ M,∀ K ⊆ J,D.wide.TargetTree M' (realCoords B.Y B.b) bg K U le_rfl) ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] F := by
  obtain ⟨U,J,hJ,⟨hu,k,A,hf⟩,he⟩ := h
  obtain ⟨M,hM⟩ := D.wide.exists_fixed
  refine ⟨max M A,J,U,hJ,?_,he⟩
  intro E hE K hK
  have hc : D.wide.FreezeContext E (realCoords B.Y B.b) bg :=
    ⟨hM.widen ((le_max_left ..).trans hE),hg.analytic,hg.symmetric⟩
  have ht := D.wide_rule.symm.target_tree hc hJ hu hf ((le_max_right ..).trans hE)
  exact ⟨(hu.restrict hK).legal,ht.border,ht.frozen⟩
theorem InitialValue.target (h : G.InitialValue bg F) (hg : G.Linked bg) :
    ∃ M J U,J ∈ 𝓝 (incline B.Y B.b) ∧
      (∀ M' ≥ M,∀ K ⊆ J,D.wide.TargetTree M' (realCoords B.Y B.b) bg K U le_rfl) ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] F :=
  (h.jetted hg).target hg
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.JetTarget
section -- module Hilbert16.Flags.Intrinsic.FolioStart
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Complexify Elimination Transfer
variable {α ι : Type} [Fintype ι] {D : System α} {B : Box} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
public structure Collection where
  τ : Type
  m : Filter τ
  regs : τ → D.wide.Register bg (realCoords B.Y B.b)
  accepts : ∀ M,∀ᶠ t in m,(regs t).Fewer (Register.first D.wide M bg (realCoords B.Y B.b))
public def start (C : Collection (D:=D) bg) : G.Folio (Fin (Module.finrank ℝ B.Y)) where
  y := realCoords B.Y B.b
  bg := bg
  ρ := id
  analytic := analyticAt_id
  view := G.pointAt (incline B.Y) Prod.snd
  τ := C.τ
  m := C.m
  regs := C.regs
variable {G bg} (C : Collection (D:=D) bg) {F : B.X × B.Y → ℂ} {f : B.Scalar}
theorem Collection.covers (h : G.Linked bg) (hf : G.InitialValue bg F) :
    (start G bg C).Presented F := by
  obtain ⟨M,J,U,hJ,hu,he⟩ := hf.target h
  have hv := (hu M le_rfl J Subset.rfl).register
  refine ⟨U,⟨⟨J,hJ,?_⟩,(C.accepts M).mono fun _ h => h.checked hv.checked⟩,he⟩
  simpa only [start,image_id] using hv.legal
public structure Basics (P : G.Folio ι) : Prop where
  ordinary : ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ P.algebra.ring
  power : ∀ a,G.W.monomial a ∈ P.algebra.ring
theorem Collection.basics (h : G.Linked bg) : (start G bg C).Basics :=
  ⟨fun hg => C.covers h (.ordinary (G.W.regular_ordinary hg)),
    fun a => C.covers h (.ordinary (G.W.regular_monomial a))⟩
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.FolioStart
section -- module Hilbert16.Flags.Intrinsic.AxisStart
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {y : Y} {J : Set Y} {U : Tree n Y (n+1)}
theorem Development.root_analytic (h : L.Development bg J U) (hj : J ∈ 𝓝 y) :
    ∀ᶠ z in L.interiorFilter bg y,AnalyticAt ℂ U.root z := by
  obtain ⟨k,hk⟩ := h.tests
  refine ⟨J,hj,k,?_⟩
  filter_upwards [hk] with A hA β m _ B V p T ord K hi
  have ht := (hA T hi).hol
  rw [T.delay_points] at ht
  exact ht.filter_mono (T.core_zone _ _ ⟨one_pos,le_rfl⟩)
end Hilbert16.Flags.Layout
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (C : Collection (D:=D) bg)
  {F : B.X × B.Y → ℂ} {s : Filter (Point D.n (ComplexSpace B.Y))}
  (hg : G.Linked bg) (hs : s ≤ D.wide.interiorFilter bg (incline B.Y B.b))
include hg hs
theorem Collection.axis_cover (h : G.InitialValue bg F) : (start G bg C).AxisRead s F := by
  obtain ⟨U,J,hJ,⟨hu,k,A,hf⟩,he⟩ := h.jetted hg
  obtain ⟨M,hM⟩ := D.wide.exists_fixed
  let E := max M A
  have hc : D.wide.FreezeContext E (realCoords B.Y B.b) bg := ⟨hM.widen (le_max_left ..),hg.analytic,hg.symmetric⟩
  have ht := (D.wide_rule.symm.target_tree hc hJ hu hf (le_max_right M A)).register
  refine ⟨U,⟨⟨⟨J,hJ,?_⟩,(C.accepts E).mono fun _ h => h.checked ht.checked⟩,
    (hu.root_analytic hJ).filter_mono (hs.trans D.wide_rule.symm.interior_le)⟩,he⟩
  simpa only [start,image_id] using hu.legal
omit hg hs
public structure AxisBasics (P : G.Folio ι) (s : Filter (Point D.n (ι→ℂ))) : Prop where
  ordinary : ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ (P.axisRing s).ring
  power : ∀ a,G.W.monomial a ∈ (P.axisRing s).ring
include hg hs
theorem Collection.axis_basics : (start G bg C).AxisBasics s :=
  ⟨fun h => C.axis_cover hg hs (.ordinary (G.W.regular_ordinary h)),
    fun a => C.axis_cover hg hs (.ordinary (G.W.regular_monomial a))⟩
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.AxisStart
section -- module Hilbert16.Flags.Intrinsic.Unique
noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination.Box
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Box} {f g : B.X × B.Y → Y}
theorem unique_blur (hf : ∀ᶠ q in B.blurred,AnalyticAt ℝ f q) (hg : ∀ᶠ q in B.blurred,AnalyticAt ℝ g q)
    (he : f =ᶠ[B.nearby] g) : f =ᶠ[B.blurred] g := by
  obtain ⟨S,hS,J,hJ,h⟩ := mem_prod_iff.mp (hf.and hg)
  obtain ⟨X,hX,W,hW,hw⟩ := mem_prod_iff.mp hS
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨A,hA,U,hU,hu⟩ := mem_prod_iff.mp (eventually_bind.mp he)
  have ht : ∀ᶠ t in B.blur,∃ x ∈ X ∩ A,∃ z ∈ ball 0 r,t = x+z := by
    change ∀ᶠ p in B.free ×ˢ 𝓝 (0:B.X),∃ x ∈ X ∩ A,∃ z ∈ ball 0 r,p.1+p.2 = x+z
    filter_upwards [tendsto_fst.eventually (inter_mem hX hA),tendsto_snd.eventually (ball_mem_nhds _ hr)] with p hx hz
    exact ⟨_,hx,_,hz,rfl⟩
  filter_upwards [tendsto_fst.eventually ht,tendsto_snd.eventually (inter_mem hJ hU)] with p ht hy
  obtain ⟨x,⟨hx,ha⟩,z,hz,hp⟩ := ht
  let e := fun w : B.X => (x+w,p.2)
  have ha' (w) : AnalyticAt ℝ e w := (analyticAt_const.add analyticAt_id).prod analyticAt_const
  have hg' (w) (hv : w ∈ ball 0 r) : AnalyticAt ℝ f (e w) ∧ AnalyticAt ℝ g (e w) :=
    h ⟨hw (a:=(x,w)) ⟨hx,hb hv⟩,hy.1⟩
  have ha₁ : AnalyticOnNhd ℝ (f ∘ e) (ball 0 r) := fun w hv => (hg' w hv).1.comp (ha' _)
  have ha₂ : AnalyticOnNhd ℝ (g ∘ e) (ball 0 r) := fun w hv => (hg' w hv).2.comp (ha' _)
  have h₀ : f =ᶠ[𝓝 (e 0)] g := by
    rw [show e 0 = (x,p.2) from Prod.ext (add_zero _) rfl]
    exact hu ⟨ha,hy.2⟩
  have hq := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ (convex_ball _ _).isPreconnected
    (mem_ball_self hr) (h₀.comp_tendsto (ha' _).continuousAt.tendsto) hz
  simpa only [comp_apply,show e z = p from Prod.ext hp.symm rfl] using hq
lemma blur_slope {u v : B.Scalar} {t : B.X × B.Y} (ha : ∀ᶠ q in B.blurred,AnalyticAt ℝ u q)
    (hb : ∀ᶠ q in B.blurred,AnalyticAt ℝ v q) {k : B.Scalar} (hf : u =ᶠ[B.nearby] k)
    (hg : v =ᶠ[B.nearby] Scales.diff k t) : Scales.diff u t =ᶠ[B.blurred] v := by
  apply unique_blur (ha.mono fun _ h => Scales.analytic_diff h _) hb
  apply Filter.EventuallyEq.trans _ hg.symm
  refine eventually_bind.mpr ?_
  filter_upwards [eventually_bind.mp hf] with x hx
  exact (Filter.EventuallyEq.fderiv (𝕜:=ℝ) hx).mono fun _ h => DFunLike.congr_fun h t
end Hilbert16.Elimination.Box
namespace Hilbert16.Insertion.StateGraph
open Elimination
variable {B : Box} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : B.X × B.Y → Y}
lemma TraceOnBlur.at_center (T : TraceOnBlur (B:=B) f) {c : Y} (ht : Tendsto f B.ranges (𝓝 c)) :
    Tendsto T.value B.blurred (𝓝 c) := by
  obtain ⟨b,hb⟩ := T.limit.self_of_nhds
  have : B.ranges.NeBot := B.hits.neBot
  have he := tendsto_nhds_unique ((hb.mono_left B.ranges_le_blurred).congr' (T.reads.filter_mono B.ranges_le_nearby)) ht
  exact he ▸ hb
theorem Reports.limit_blur {α : Type} {D : System α} {G : StateGraph D B} {R : B.GermRing}
    (h : G.Reports R) {f k : B.Scalar} (hf : f ∈ R.full) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c))
    (ha : ∀ᶠ q in B.blurred,AnalyticAt ℝ k q) (he : k =ᶠ[B.nearby] f) : Tendsto k B.blurred (𝓝 c) := by
  obtain ⟨T⟩ := h.trace hf ht
  exact (T.at_center ht).congr' (Box.unique_blur T.analytic ha (T.reads.trans he.symm))
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Unique
section -- module Hilbert16.Flags.Intrinsic.RootOnBlur
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Parameter
open Elimination
variable (P : Parameter) (B : Box)
lemma join_blur : Tendsto (P.join B) (B.blurred ×ˢ 𝓝 P.c) (P.box B).blurred :=
  (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
public def joinLinear : (B.X × B.Y) × ℝ →L[ℝ] (P.box B).X × (P.box B).Y :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).toContinuousLinearMap
lemma vertical_join {k : (P.box B).Scalar} {q : (B.X × B.Y) × ℝ} (h : DifferentiableAt ℝ k (P.join B q)) :
    vertical (k ∘ P.join B) 1 q = Scales.diff k (0,0,1) (P.join B q) := by
  let J := P.joinLinear B
  change vertical (k ∘ P.join B) (0+1) q = _
  have ht := h.hasFDerivAt.comp q J.hasFDerivAt
  rw [vertical_succ (by rw [vertical_zero];exact ht.differentiableAt),vertical_zero,ht.fderiv]
  rfl
end Hilbert16.Insertion.Parameter
namespace Hilbert16.Insertion.StateGraph
open Elimination Box.GermRing
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B} {P : Parameter}
  {H : StateGraph D (P.box B)} {R : (P.box B).GermRing} {F : (P.box B).Scalar} {u : B.Scalar}
lemma Reports.diff_blur {R : B.GermRing} (h : G.Reports R) {f k : B.Scalar} (hf : f ∈ R.full)
    {v : B.X × B.Y} {c : ℝ} (ht : Tendsto (Scales.diff f v) B.ranges (𝓝 c))
    (ha : ∀ᶠ q in B.blurred,AnalyticAt ℝ k q) (he : k =ᶠ[B.nearby] f) :
    Tendsto (Scales.diff k v) B.blurred (𝓝 c) := by
  obtain ⟨T⟩ := h.trace (partials hf v) ht
  exact (T.at_center ht).congr' (Box.blur_slope ha T.analytic he T.reads).symm
variable (h : G.RealPivot P H F u) (report : H.Reports R) (hf : F ∈ R.full)
include h report hf
theorem RealPivot.coordinate {k : (P.box B).Scalar}
    (ha : ∀ᶠ x in (P.box B).blurred,AnalyticAt ℝ k x) (he : k =ᶠ[(P.box B).nearby] F) :
    Nonempty (Coordinate B.blurred (k ∘ P.join B) P.c) := by
  obtain ⟨c,hc,hd⟩ := h.simple
  have hv := (report.diff_blur hf hd ha he).comp (P.join_blur B)
  have hu := (report.limit_blur hf h.base ha he).comp (P.join_blur B)
  have ht := (P.join_blur B).eventually ha
  have hx : Tendsto (vertical (k ∘ P.join B) 1) (B.blurred ×ˢ 𝓝 P.c) (𝓝 c) :=
    hv.congr' (ht.mono fun _ ht => (P.vertical_join B ht.differentiableAt).symm)
  have hk : ∀ᶠ x in B.blurred ×ˢ 𝓝 P.c,AnalyticAt ℝ (k ∘ P.join B) x :=
    ht.mono fun x ht => ht.comp_of_eq ((P.joinLinear B).analyticAt x) rfl
  simpa only [Nat.sub_self,vertical_zero] using contact one_pos hc hk hx (by simpa only [Nat.sub_self,vertical_zero] using hu)
omit report hf in
lemma RealPivot.section_near : Tendsto (P.sectionAt u) B.nearby (P.box B).nearby :=
  (P.join_nearby B).comp (tendsto_id.prodMk (Box.tendsto_nearby h.limit (h.analytic.mono fun _ hx => hx.continuousAt)))
public structure RootOnBlur (P : Parameter) (F : (P.box B).Scalar) (u : B.Scalar) where
  field : (P.box B).Scalar
  analytic : ∀ᶠ x in (P.box B).blurred,AnalyticAt ℝ field x
  reads : field =ᶠ[(P.box B).nearby] F
  chart : Coordinate B.blurred (field ∘ P.join B) P.c
  agrees : Prod.snd ∘ chart.centre =ᶠ[B.nearby] u
theorem RealPivot.restored : Nonempty (RootOnBlur P F u) := by
  obtain ⟨T⟩ := report.trace hf h.base
  obtain ⟨C⟩ := h.coordinate report hf T.analytic T.reads
  refine ⟨⟨T.value,T.analytic,T.reads,C,?_⟩⟩
  have hv := Box.tendsto_nearby h.limit (h.analytic.mono fun _ hx => hx.continuousAt)
  filter_upwards [((tendsto_id.mono_right B.nearby_le_blurred).prodMk tendsto_const_nhds).eventually C.large,
    hv.eventually (Metric.closedBall_mem_nhds _ C.pos),h.section_near.eventually T.reads,h.zero] with x hu hx he hz
  exact congrArg Prod.snd (C.recover hu hx (he.trans hz))
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.RootOnBlur
section -- module Hilbert16.Flags.Intrinsic.Recipe
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
variable {B : Box} {R S : B.GermRing}
public def Ordinary (R : B.GermRing) :=
  ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ R.ring
lemma Ordinary.full (h : R.Ordinary) {s : B.Y → ℝ} (hs : AnalyticAt ℝ s B.b) :
    s ∘ Prod.snd ∈ R.full := by
  let P := fun f : B.Scalar => ∃ g : B.Y → ℝ,AnalyticAt ℝ g B.b ∧ g ∘ Prod.snd =ᶠ[B.nearby] f
  have he : Tendsto Prod.snd B.nearby (𝓝 B.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  refine closed (P:=P) ?_ ?_ ?_ ⟨s,hs,.rfl⟩
  · rintro _ ⟨g,hg,hf⟩
    exact R.germ (h hg) hf
  · rintro _ ⟨g,hg,hf⟩
    refine eventually_bind.mpr ?_
    filter_upwards [(he.eventually hg.eventually_analyticAt).filter_mono B.ranges_le_nearby,eventually_bind.mp hf] with x hx hf
    exact ((hx.comp analyticAt_snd).congr hf).eventually_analyticAt
  rintro f ⟨g,hg,hf⟩ v
  refine ⟨Scales.diff g v.2,Scales.analytic_diff hg _,?_⟩
  have hd : fderiv ℝ (g ∘ Prod.snd) =ᶠ[B.nearby] fderiv ℝ f := by
    exact eventually_bind.mpr ((eventually_bind.mp hf).mono fun _ he => Filter.EventuallyEq.fderiv (𝕜:=ℝ) he)
  filter_upwards [he.eventually hg.eventually_analyticAt,hd] with x hx hd
  change fderiv ℝ g x.2 v.2 = fderiv ℝ f x v
  rw [← hd,(hx.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).fderiv]
  rfl
lemma full_of_le (h : R.full ≤ S.ring) : R.full ≤ S.full :=
  fun _ hf => closed (P:=fun f => f ∈ R.full) (fun _ h' => h h') (fun _ h' => analytic h') (fun _ h' => partials h') hf
end Hilbert16.Elimination.Box.GermRing
namespace Hilbert16.Insertion
open Elimination Box.GermRing
public def Parameter.fixed (c : ℝ) : Parameter := ⟨id,strictMono_id,fun _ => c,c,tendsto_const_nhds⟩
namespace StateGraph
public structure Recipe where
  valid : ∀ {α D B}, StateGraph (α:=α) D B → B.GermRing → Prop
  ordinary : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → R.Ordinary
  report : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → G.Reports R
  initial : ∀ {α D B} {G : StateGraph (α:=α) D B},G.AffineState →
    ∃ R bg,valid G R ∧ G.Linked bg ∧ ∀ {f},G.InitialValue bg (Complex.ofReal ∘ f) → f ∈ R.ring
  trial : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → ∀ c,
    ∃ S,valid ((Parameter.fixed c).graph G) S ∧ ∀ f ∈ R.full,f ∘ (Parameter.fixed c).old B ∈ S.ring
  solve : ∀ {α D B} {G : StateGraph (α:=α) D B} {P H F u R},
    G.RealPivot P H F u → valid H R → F ∈ R.full →
    ∃ S,valid G S ∧ ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.ring
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {R : B.GermRing} (F : Recipe)
lemma Recipe.read (hr : F.valid G R) {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) : g ∘ Prod.snd ∈ R.full :=
  Ordinary.full (F.ordinary hr) hg
theorem Recipe.with_trial (hr : F.valid G R) (c : ℝ) :
    ∃ S,F.valid ((Parameter.fixed c).graph G) S ∧ ∀ f ∈ R.full,f ∘ (Parameter.fixed c).old B ∈ S.full := by
  obtain ⟨S,hs,hh⟩ := F.trial hr c
  refine ⟨S,hs,?_⟩
  let p := (Parameter.fixed c).old B
  have ht := ((Parameter.fixed c).cover G).ambient
  intro f hf k
  induction k generalizing f with
  | zero => exact ⟨hh f hf,(ht.eventually (Box.GermRing.analytic hf)).mono fun _ hx => hx.comp (p.analyticAt _)⟩
  | succ k ih =>
    refine ⟨ih f hf,fun v => (ih _ (partials hf (p v))).congr ?_⟩
    filter_upwards [ht.eventually (Box.GermRing.analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x p.hasFDerivAt).fderiv v).symm
end StateGraph
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.Intrinsic.Recipe
section -- module Hilbert16.Flags.Intrinsic.Envelope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
variable {B J : Box} (R : B.GermRing) {T : J.GermRing} {e : J.X × J.Y → B.X × B.Y}
public def envelope : B.GermRing where
  ring :=
    { carrier := {f | ∀ S : B.GermRing,S.Operates → R.full ≤ S.ring → f ∈ S.ring}
      zero_mem' := fun S _ _ => S.ring.zero_mem
      one_mem' := fun S _ _ => S.ring.one_mem
      add_mem' := fun hu hv S ho h => S.ring.add_mem (hu S ho h) (hv S ho h)
      mul_mem' := fun hu hv S ho h => S.ring.mul_mem (hu S ho h) (hv S ho h)
      neg_mem' := fun hu S ho h => S.ring.neg_mem (hu S ho h) }
  germ hf he S ho h := S.germ (hf S ho h) he
  constants c S _ _ := S.constants c
lemma envelope_operates : R.envelope.Operates := by
  intro I _ H b s hf ht hs S ho h
  exact ho (fun i => hf i S ho h) ht hs
lemma full_envelope : R.full ≤ R.envelope.ring := fun _ hf _ _ h => h hf
variable {R} {f : B.Scalar}
theorem envelope_pull (ht : Tendsto e J.nearby B.nearby) (ho : T.Operates)
    (hp : ∀ f ∈ R.full,f ∘ e ∈ T.ring) (hf : f ∈ R.envelope.ring) : f ∘ e ∈ T.ring := by
  let S : B.GermRing :=
    { ring :=
        { carrier := {u | u ∘ e ∈ T.ring}
          zero_mem' := T.ring.zero_mem
          one_mem' := T.ring.one_mem
          add_mem' := fun hu hv => T.ring.add_mem hu hv
          mul_mem' := fun hu hv => T.ring.mul_mem hu hv
          neg_mem' := fun hu => T.ring.neg_mem hu }
      constants := T.constants
      germ := fun h he => T.germ h (he.comp_tendsto ht) }
  refine hf S ?_ hp
  intro I _ U b s hu hV hs
  exact ho (F:=U ∘ e) hu (hV.comp ht) hs
end Hilbert16.Elimination.Box.GermRing
end
end -- module Hilbert16.Flags.Intrinsic.Envelope
section -- module Hilbert16.Flags.Intrinsic.SolveFull
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box.GermRing
variable {B : Box} (P : Parameter) {f : (P.box B).Scalar} {u : B.Scalar}
lemma Parameter.diff_section {x : (B.X × B.Y)} (hu : DifferentiableAt ℝ u x)
    (hf : DifferentiableAt ℝ f (P.sectionAt u x)) (v : (B.X × B.Y)) :
    Scales.diff (f ∘ P.sectionAt u) v x =
      Scales.diff f (v.1,v.2,0) (P.sectionAt u x) +
      Scales.diff u v x * Scales.diff f (0,0,1) (P.sectionAt u x) := by
  have hv := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hu.hasFDerivAt)
  have h := hf.hasFDerivAt.comp x hv
  rw [Scales.diff,h.fderiv]
  change fderiv ℝ f (P.sectionAt u x) (v.1,v.2,Scales.diff u v x) = _
  rw [show (v.1,v.2,Scales.diff u v x) = (v.1,v.2,0) + Scales.diff u v x • (0,0,(1:ℝ)) by simp,
    map_add,map_smul]
  rfl
namespace StateGraph
variable {α : Type} {D : System α} {G : StateGraph D B} {P} {H : StateGraph D (P.box B)}
   {K a : (P.box B).Scalar} (k : G.RealPivot P H K u)
include k
lemma RealPivot.smooth : ∀ᶠ x in B.nearby,AnalyticAt ℝ u x :=
  eventually_bind.mpr (k.analytic.mono fun _ hx => hx.eventually_analyticAt)
lemma RealPivot.diff (hk : ∀ᶠ x in (P.box B).nearby,AnalyticAt ℝ K x)
    (ha : a * Scales.diff K (0,0,1) =ᶠ[(P.box B).nearby] 1) (v : (B.X × B.Y)) :
    Scales.diff u v =ᶠ[B.nearby] (-Scales.diff K (v.1,v.2,0) * a) ∘ P.sectionAt u := by
  have hh : ∀ᶠ x in B.nearby,Scales.diff (K ∘ P.sectionAt u) v x = 0 := by
    refine eventually_bind.mpr ?_
    filter_upwards [eventually_bind.mp k.zero] with x hx
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜:=ℝ) hx] with y hy
    simp [Scales.diff,hy]
  filter_upwards [hh,k.smooth,k.section_near.eventually hk,k.section_near.eventually ha] with x hh hu hk ha
  rw [P.diff_section hu.differentiableAt hk.differentiableAt v] at hh
  simp only [Pi.one_apply,Pi.mul_apply] at ha
  simp only [comp_apply,Pi.mul_apply,Pi.neg_apply]
  linear_combination a (P.sectionAt u x) * hh - Scales.diff u v x * ha
theorem RealPivot.pull_full {R : (P.box B).GermRing} {S : B.GermRing}
    (hk : K ∈ R.full) (ha : a ∈ R.full) (he : a * Scales.diff K (0,0,1) =ᶠ[(P.box B).nearby] 1)
    (hp : ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.ring) {f} (hf : f ∈ R.full) :
    f ∘ P.sectionAt u ∈ S.full := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨hp f hf,?_⟩
    filter_upwards [k.smooth,k.section_near.eventually (Box.GermRing.analytic hf)] with x hu hf
    exact hf.comp (analyticAt_fst.prod (analyticAt_snd.prod hu))
  | succ n ih =>
    refine ⟨ih hf,fun v => ?_⟩
    have hu := (ih (R.full.mul_mem (R.full.neg_mem (partials hk (v.1,v.2,0))) ha)).congr
      (k.diff (Box.GermRing.analytic hk) he v).symm
    refine ((ih (partials hf (v.1,v.2,0))).add (hu.mul (ih (partials hf (0,0,1))))).congr ?_
    filter_upwards [k.smooth,k.section_near.eventually (Box.GermRing.analytic hf)] with x hu hf
    exact (P.diff_section hu.differentiableAt hf.differentiableAt v).symm
end StateGraph
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.Intrinsic.SolveFull
section -- module Hilbert16.Flags.Intrinsic.OneField
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box.GermRing
variable {B : Box} {α : Type} {D : System α} {G : StateGraph D B}
  (P : Parameter) (u : B.Scalar)
public def Parameter.residual := (P.value B : (P.box B).Scalar) - u ∘ P.old B
include G in
lemma Parameter.residual_diff (ha : ∀ᶠ x in B.nearby,AnalyticAt ℝ u x) :
    Scales.diff (P.residual u) (0,0,1) =ᶠ[(P.box B).nearby] 1 := by
  filter_upwards [(P.cover G).ambient.eventually ha] with x hx
  have ht := (P.value B).hasFDerivAt.sub (hx.differentiableAt.hasFDerivAt.comp x (P.old B).hasFDerivAt)
  rw [Scales.diff,Parameter.residual,ht.fderiv]
  change 1 - fderiv ℝ u (P.old B x) 0 = 1
  simp
lemma Parameter.pivot (ht : Tendsto u B.ranges (𝓝 P.c)) (ha : ∀ᶠ x in B.nearby,AnalyticAt ℝ u x) :
    G.RealPivot P (P.graph G) (P.residual u) u where
  free := rfl
  center := rfl
  state := .rfl
  limit := ht
  analytic := ha.filter_mono B.ranges_le_nearby
  zero := .of_forall fun _ => sub_self _
  base := by
    have h := (P.values B).sub (ht.comp (P.goes B))
    rw [sub_self] at h
    exact h
  simple := ⟨1,one_ne_zero,tendsto_const_nhds.congr' (((P.residual_diff (G:=G) u ha).filter_mono (P.box B).ranges_le_nearby).symm)⟩
namespace StateGraph.Recipe
variable {u P} {R : B.GermRing} {S : (P.box B).GermRing} (F : Recipe)
theorem solve_one (hs : F.valid (P.graph G) S) (hR : ∀ f ∈ R.full,f ∘ P.old B ∈ S.full)
    (hu : u ∈ R.full) (ht : Tendsto u B.ranges (𝓝 P.c)) :
    ∃ T,F.valid G T ∧ R.full ≤ T.full ∧ ∀ f ∈ S.full,f ∘ P.sectionAt u ∈ T.full := by
  have hp := P.pivot (G:=G) u ht (Box.GermRing.analytic hu)
  have hk : P.residual u ∈ S.full := S.full.sub_mem (F.read hs analyticAt_snd) (hR _ hu)
  obtain ⟨T,hT,h⟩ := F.solve hp hs hk
  have he : 1 * Scales.diff (P.residual u) (0,0,1) =ᶠ[(P.box B).nearby] 1 := by
    rw [one_mul]
    exact P.residual_diff (G:=G) u (Box.GermRing.analytic hu)
  have hb : ∀ f ∈ S.full,f ∘ P.sectionAt u ∈ T.full :=
    fun _ hf => hp.pull_full hk S.full.one_mem he h hf
  exact ⟨T,hT,fun _ hf => hb _ (hR _ hf),hb⟩
end StateGraph.Recipe
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.Intrinsic.OneField
section -- module Hilbert16.Flags.Intrinsic.Tuple
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Recipe
open Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {R : B.GermRing} (F : Recipe) {I : Type} [Fintype I] [DecidableEq I]
  {U : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : B.Y × (I → ℝ) → ℝ}
private def replace (i : I) (x : (B.Y × ℝ) × (I → ℝ)) :=
  (x.1.1,fun j => if j = i then x.1.2 else x.2 j)
private lemma analytic_replace (i : I) (x : (B.Y × ℝ) × (I → ℝ)) :
    AnalyticAt ℝ (replace (B:=B) i) x := by
  apply (analyticAt_fst.comp analyticAt_fst).prod
  refine AnalyticAt.pi (fun j => ?_)
  split
  · exact analyticAt_snd.comp analyticAt_fst
  exact ((ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
private def subsetValue (k : Finset I) (b : I → ℝ) (s : B.Y × (I → ℝ) → ℝ) (U : B.X × B.Y → I → ℝ) : B.Scalar :=
  fun x => s (x.2,fun i => if i ∈ k then U x i else b i)
private theorem partial_tuple (k : Finset I) (hr : F.valid G R) (h : ∀ i,(fun x => U x i) ∈ R.full)
    (ht : Tendsto U B.ranges (𝓝 b)) (hs : AnalyticAt ℝ s (B.b,b)) :
    ∃ S,F.valid G S ∧ R.full ≤ S.full ∧ subsetValue k b s U ∈ S.full := by
  induction k using Finset.induction generalizing B with
  | empty =>
    have ha : AnalyticAt ℝ (fun y => s (y,b)) B.b :=
      hs.comp_of_eq (analyticAt_id.prod analyticAt_const : AnalyticAt ℝ (fun y => (y,b)) B.b) rfl
    refine ⟨R,hr,le_rfl,?_⟩
    rw [show subsetValue ∅ b s U = (fun y => s (y,b)) ∘ Prod.snd by ext x;simp [subsetValue]]
    exact F.read hr ha
  | insert i k hi ih =>
    let P := Parameter.fixed (b i)
    obtain ⟨V,hV,hp⟩ := F.with_trial hr (b i)
    have he : replace (B:=B) i ((P.box B).b,b) = (B.b,b) := by
      refine Prod.ext rfl ?_
      ext j
      change (if j = i then b i else b j) = b j
      split <;> simp_all
    obtain ⟨W,hW,hv,hw⟩ := ih (B:=P.box B) (U:=U ∘ P.old B) hV (fun j => hp _ (h j))
      (ht.comp (P.goes B)) (hs.comp_of_eq (analytic_replace i _) he)
    obtain ⟨S,hS,hr,hz⟩ := F.solve_one hW (fun j hj => hv (hp j hj)) (h i) (tendsto_pi_nhds.mp ht i)
    refine ⟨S,hS,hr,Box.GermRing.congr (hz _ hw) (.of_forall fun x => ?_)⟩
    change s (x.2,fun j => if j = i then U x i else if j ∈ k then U x j else b j) = _
    apply congrArg s
    refine Prod.ext rfl ?_
    ext j
    by_cases hj : j = i <;> simp [hj]
omit [DecidableEq I] in
theorem tuple {s : (I → ℝ) → ℝ} (hr : F.valid G R) (h : ∀ i,(fun x => U x i) ∈ R.full)
    (ht : Tendsto U B.ranges (𝓝 b)) (hs : AnalyticAt ℝ s b) :
    ∃ S,F.valid G S ∧ R.full ≤ S.full ∧ s ∘ U ∈ S.full := by
  classical
  obtain ⟨S,hS,hR,hv⟩ := F.partial_tuple Finset.univ hr h ht
    (hs.comp_of_eq (analyticAt_snd : AnalyticAt ℝ Prod.snd (B.b,b)) rfl)
  exact ⟨S,hS,hR,Box.GermRing.congr hv (.of_forall fun x => by simp [subsetValue])⟩
end Hilbert16.Insertion.StateGraph.Recipe
end
end -- module Hilbert16.Flags.Intrinsic.Tuple
section -- module Hilbert16.Flags.Intrinsic.Extendible
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Recipe
open Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} (F : Recipe) (G : StateGraph D B)
  (R : B.GermRing)
public def Reached (f : B.Scalar) :=
  ∀ S,F.valid G S → R.full ≤ S.full → ∃ T,F.valid G T ∧ S.full ≤ T.full ∧ f ∈ T.full
variable {F G R} {f g : B.Scalar}
lemma Reached.now (hf : f ∈ R.full) : F.Reached G R f := fun S hs h => ⟨S,hs,le_rfl,h hf⟩
lemma Reached.congr (hf : F.Reached G R f) (he : f =ᶠ[B.nearby] g) : F.Reached G R g := by
  intro S hs h
  obtain ⟨T,ht,hu,hf⟩ := hf S hs h
  exact ⟨T,ht,hu,Box.GermRing.congr hf he⟩
lemma Reached.neg (hf : F.Reached G R f) : F.Reached G R (-f) := by
  intro S hs h
  obtain ⟨T,ht,hu,hf⟩ := hf S hs h
  exact ⟨T,ht,hu,T.full.neg_mem hf⟩
lemma Reached.binary (hf : F.Reached G R f) (hg : F.Reached G R g) {u : B.Scalar}
    (h : ∀ S : B.GermRing, f ∈ S.full → g ∈ S.full → u ∈ S.full) : F.Reached G R u := by
  intro S hs hr
  obtain ⟨T,ht,hv,hf⟩ := hf S hs hr
  obtain ⟨U,hu,hw,hg⟩ := hg T ht (hr.trans hv)
  exact ⟨U,hu,hv.trans hw,h U (hw hf) hg⟩
variable (F G R)
public def reachable : B.GermRing where
  ring :=
    { carrier := F.Reached G R
      zero_mem' := Reached.now R.full.zero_mem
      one_mem' := Reached.now R.full.one_mem
      add_mem' := fun h k => Reached.binary h k (fun S => S.full.add_mem)
      mul_mem' := fun h k => Reached.binary h k (fun S => S.full.mul_mem)
      neg_mem' := fun h => Reached.neg h }
  germ := fun h he => Reached.congr h he
  constants c := Reached.now (fun k => Layer.constants R k c)
variable {G R}
lemma reached_many {I : Type} {u : I → B.Scalar} (k : Finset I) (hu : ∀ i,F.Reached G R (u i))
    {S} (hs : F.valid G S) (hr : R.full ≤ S.full) :
    ∃ T,F.valid G T ∧ S.full ≤ T.full ∧ ∀ i ∈ k,u i ∈ T.full := by
  classical
  induction k using Finset.induction with
  | empty => exact ⟨S,hs,le_rfl,by simp⟩
  | insert i k _ ih =>
    obtain ⟨T,ht,hv,hk⟩ := ih
    obtain ⟨V,hV,hw,hi⟩ := hu i T ht (hr.trans hv)
    refine ⟨V,hV,hv.trans hw,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    exact hw (hk j hj)
lemma reachable_operates : (F.reachable G R).Operates := by
  intro I _ U b u h ht hu S hs hr
  obtain ⟨T,hT,hv,he⟩ := F.reached_many Finset.univ h hs hr
  obtain ⟨V,hV,hw,hg⟩ := F.tuple hT (fun i => he i (Finset.mem_univ i)) (ht.mono_left B.ranges_le_nearby) hu
  exact ⟨V,hV,hv.trans hw,hg⟩
theorem extend (hr : F.valid G R) (hf : f ∈ R.envelope.ring) :
    ∃ S,F.valid G S ∧ R.full ≤ S.full ∧ f ∈ S.full :=
  hf (F.reachable G R) F.reachable_operates (fun _ h => Reached.now h) R hr le_rfl
end Hilbert16.Insertion.StateGraph.Recipe
end
end -- module Hilbert16.Flags.Intrinsic.Extendible
section -- module Hilbert16.Flags.Intrinsic.Complete
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {P : Parameter} {H : StateGraph D (P.box B)} {K : (P.box B).Scalar} {u : B.Scalar}
lemma RealPivot.powers (k : G.RealPivot P H K u) (a : Exponent (D.n+1)) :
    H.W.monomial a ∘ P.sectionAt u =ᶠ[B.nearby] G.W.monomial a := by
  rw [G.mono,H.mono]
  filter_upwards [k.state] with x hx
  exact congrArg (D.W.monomial a) (Prod.ext (DFunLike.congr_fun k.free x.1).symm hx.symm)
namespace Recipe
variable (F : Recipe)
theorem solve_extended (k : G.RealPivot P H K u) {R : (P.box B).GermRing}
    (hr : F.valid H R) (hk : K ∈ R.envelope.ring) :
    ∃ S,F.valid G S ∧ ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.full := by
  obtain ⟨V,hv,hR,hk⟩ := F.extend hr hk
  let v := Scales.diff K (0,0,1)
  obtain ⟨c,hc,ht⟩ := k.simple
  have hd : v ∈ V.full := partials hk _
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  obtain ⟨T,hT,hV,hi⟩ := F.tuple (U:=fun x (_:Unit) => v x) (b:=fun _ => c) hv
    (fun _ => hd) (tendsto_pi_nhds.mpr fun _ => ht) ((p.analyticAt _).inv hc)
  have ha : v⁻¹ ∈ T.full := hi
  have he : v⁻¹ * v =ᶠ[(P.box B).nearby] 1 := by
    have hl := Box.tendsto_nearby ht (((Box.GermRing.analytic hd).filter_mono (P.box B).ranges_le_nearby).mono fun _ h => h.continuousAt)
    exact (hl.eventually (eventually_ne_nhds hc)).mono fun _ hh => inv_mul_cancel₀ hh
  obtain ⟨S,hs,hp⟩ := F.solve k hT (hV hk)
  exact ⟨S,hs,fun _ hf => k.pull_full (hV hk) ha he hp (hV (hR hf))⟩
public def effective (G : StateGraph D B) (R : B.GermRing) :=
  ∃ S : B.GermRing,F.valid G S ∧ (∀ a,G.W.monomial a ∈ S.full) ∧ R = S.envelope
public def protocol : Protocol where
  valid := F.effective
  operates := by
    rintro α D B G _ ⟨S,_,_,rfl⟩
    exact S.envelope_operates
  ordinary := by
    rintro α D B G _ ⟨S,hS,_,rfl⟩ g hg
    exact S.full_envelope (F.read hS hg)
  power := by
    rintro α D B G _ ⟨S,_,hp,rfl⟩ a
    exact S.full_envelope (hp a)
  report := by
    rintro α D B G _ ⟨S,hS,_,rfl⟩ f hf
    obtain ⟨T,hT,_,hf⟩ := F.extend hS (Box.GermRing.mem hf)
    exact F.report hT hf
  initial := by
    intro α D B G ha
    obtain ⟨R,bg,hR,hg,he⟩ := F.initial ha
    refine ⟨R.envelope,bg,⟨R,hR,?_,rfl⟩,hg,fun {_} hf => R.full_envelope (hg.initial_full he hf)⟩
    exact fun a => hg.initial_full he (.ordinary (G.W.regular_monomial a))
  solve := by
    rintro α D B G P H K u _ k ⟨R,hR,hp,rfl⟩ hk
    obtain ⟨S,hS,he⟩ := F.solve_extended k hR (Box.GermRing.mem hk)
    refine ⟨S.envelope,⟨S,hS,?_,rfl⟩,?_⟩
    · exact fun a => Box.GermRing.congr (he _ (hp a)) (k.powers a)
    exact fun _ hf => envelope_pull k.section_near S.envelope_operates (fun _ ht => S.full_envelope (he _ ht)) (Box.GermRing.mem hf)
end Recipe
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Complete
section -- module Hilbert16.Flags.Intrinsic.FolioPull
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Complexify Elimination Transfer
variable {α ι κ : Type} [Fintype ι] [Fintype κ] {D : System α} {B C : Box}
  {G : StateGraph D B} {H : StateGraph D C} (P : H.Folio ι)
  (Q : G.Folio κ) (p : B.X × B.Y → C.X × C.Y)
public def Pulls := ∀ f ∈ P.algebra.ring,f ∘ p ∈ Q.algebra.ring
public def Transports (P : H.Folio ι) (Q : G.Folio ι) :=
  ∀ O ∈ 𝓝 (incline C.Y C.b),∀ᶠ t in P.m,∃ A ∈ 𝓝 (incline B.Y B.b),∃ R : D.wide.Register Q.bg Q.y,
    (P.regs t).panel.Transports R.panel (P.ρ '' O) (Q.ρ '' A) (D.n+1) ∧
    ∀ᶠ v in Q.m,(Q.regs v).Fewer R
variable {P Q p}
lemma pulls_of_root {Q : G.Folio ι} (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p)
    (h : ∀ U : Tree D.n (ι→ℂ) (D.n+1),P.Fits U → ∃ V : Tree D.n (ι→ℂ) (D.n+1),Q.Fits V ∧ V.root = U.root) :
    P.Pulls Q p := by
  rintro _ ⟨U,hu,hr⟩
  obtain ⟨V,hV,hf⟩ := h U hu
  refine ⟨V,hV,?_⟩
  rw [hf]
  exact (he.fun_comp U.root).trans (hr.comp_tendsto hp)
theorem Transports.pulls {Q : G.Folio ι} (h : P.Transports Q) [P.m.NeBot]
    (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p) :
    P.Pulls Q p := by
  refine pulls_of_root hp he fun U hU => ?_
  obtain ⟨O,ho,hu⟩ := hU.legal
  obtain ⟨t,hu,A,hA,R,hR,hf⟩ := ((hU.eventually hu).and (h O ho)).exists
  obtain ⟨V,hV,he,_⟩ := hR U hu
  exact ⟨V,⟨⟨A,hA,hV.legal⟩,hf.mono fun _ h => h.checked hV.checked⟩,he⟩
variable {T : Parameter} {E : StateGraph D (T.box B)} {R : E.Folio ι} {f : (T.box B).Scalar} {u : B.Scalar}
theorem Pulls.basics (h : R.Pulls Q (T.sectionAt u)) (ht : G.RealPivot T E f u) (hb : R.Basics) : Q.Basics := by
  refine ⟨fun {g} hg => ?_,fun a => Q.algebra.germ (h _ (hb.power a)) (ht.powers a)⟩
  have hv : AnalyticAt ℝ (g ∘ Prod.fst) (B.b,T.c) := hg.comp_of_eq analyticAt_fst rfl
  exact h _ (hb.ordinary hv)
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.FolioPull
section -- module Hilbert16.Flags.Intrinsic.AxisPulls
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Complexify Elimination Transfer
variable {α ι κ : Type} [Fintype ι] [Fintype κ] {D : System α} {B C : Box}
  {G : StateGraph D B} {H : StateGraph D C} (P : H.Folio ι) (s : Filter (Point D.n (ι→ℂ)))
  (Q : G.Folio ι) (t : Filter (Point D.n (ι→ℂ))) (p : B.X × B.Y → C.X × C.Y)
public def AxisPulls := ∀ f ∈ (P.axisRing s).ring,f ∘ p ∈ (Q.axisRing t).ring
public def Transfers (P : H.Folio ι) (Q : G.Folio ι) :=
  ∀ O ∈ 𝓝 (incline C.Y C.b),∀ᶠ t in P.m,∃ A ∈ 𝓝 (incline B.Y B.b),∃ R : D.wide.Register Q.bg Q.y,
    (P.regs t).panel.Transports R.panel (P.ρ '' O) (Q.ρ '' A) (D.n+1) ∧
    ∀ᶠ v in Q.m,(Q.regs v).Refines R
variable {P Q p s t}
lemma axis_of_root (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p)
    (h : ∀ U : Tree D.n (ι→ℂ) (D.n+1),P.OnAxis s U → ∃ V : Tree D.n (ι→ℂ) (D.n+1),Q.OnAxis t V ∧ V.root = U.root) :
    P.AxisPulls s Q t p := by
  rintro _ ⟨U,hu,hr⟩
  obtain ⟨V,hV,hf⟩ := h U hu
  refine ⟨V,hV,?_⟩
  rw [hf]
  exact (he.fun_comp U.root).trans (hr.comp_tendsto hp)
theorem Transfers.axis (h : P.Transfers Q) [P.m.NeBot] (ht : t ≤ s)
    (hp : Tendsto p B.nearby C.nearby) (he : Q.view =ᶠ[B.nearby] P.view ∘ p) :
    P.AxisPulls s Q t p := by
  refine axis_of_root hp he fun U hU => ?_
  obtain ⟨O,ho,hu⟩ := hU.1.legal
  obtain ⟨a,hu,A,hA,R,hR,hf⟩ := ((hU.1.eventually hu).and (h O ho)).exists
  obtain ⟨V,hV,he,_⟩ := hR U hu
  have hv : Q.Fits V := ⟨⟨A,hA,hV.legal⟩,hf.mono fun _ h => h.checked hV.checked⟩
  exact ⟨V,⟨hv,by rw [he];exact hU.2.filter_mono ht⟩,he⟩
variable {T : Parameter} {E : StateGraph D (T.box B)} {R : E.Folio ι} {f : (T.box B).Scalar} {u : B.Scalar}
theorem AxisPulls.basics (h : R.AxisPulls s Q t (T.sectionAt u)) (ht : G.RealPivot T E f u) (hb : R.AxisBasics s) : Q.AxisBasics t := by
  refine ⟨fun {g} hg => ?_,fun a => (Q.axisRing t).germ (h _ (hb.power a)) (ht.powers a)⟩
  have hv : AnalyticAt ℝ (g ∘ Prod.fst) (B.b,T.c) := hg.comp_of_eq analyticAt_fst rfl
  exact h _ (hb.ordinary hv)
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.AxisPulls
section -- module Hilbert16.Flags.Intrinsic.AxisRegistry
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
public structure AxisRegistry where
  valid : ∀ {α D B} {G : StateGraph (α:=α) D B} {ι} [Fintype ι],G.Folio ι → Filter (Point D.n (ι→ℂ)) → Prop
  tests : ∀ {α D B} {G : StateGraph (α:=α) D B} {ι} [Fintype ι] {P : G.Folio ι} {s},valid P s → P.AxisTests s
  start : ∀ {α D B} {G : StateGraph (α:=α) D B},G.AffineState →
    ∃ bg,∃ C : Folio.Collection (D:=D) bg,∃ s ≤ D.wide.interiorFilter bg (incline B.Y B.b),
      G.Linked bg ∧ valid (Folio.start G bg C) s
  solve : ∀ {α D B} {G : StateGraph (α:=α) D B} {T : Parameter} {H : StateGraph D (T.box B)} {f u} {ι} [Fintype ι] {P : H.Folio ι} {s},
    G.RealPivot T H f u → valid P s → P.AxisBasics s → f ∈ (P.axisRing s).full →
    ∃ Q : G.Folio ι,∃ t,valid Q t ∧ P.AxisPulls s Q t (T.sectionAt u)
namespace AxisRegistry
variable (R : AxisRegistry) {α : Type} {B : Box} {D : System α}
public def effective (G : StateGraph D B) (S : B.GermRing) :=
  ∃ (ι : Type) (_ : Fintype ι) (P : G.Folio ι) (s : Filter (Point D.n (ι→ℂ))),R.valid P s ∧ P.AxisBasics s ∧ S = P.axisRing s
public def protocol : Protocol where
  valid := R.effective
  ordinary := by
    rintro α D B G _ ⟨ι,hi,P,s,_,hb,rfl⟩
    exact hb.ordinary
  power := by
    rintro α D B G _ ⟨ι,hi,P,s,_,hb,rfl⟩
    exact hb.power
  operates := by
    rintro α D B G _ ⟨ι,hi,P,s,hv,_,rfl⟩
    exact Folio.AxisTests.operates (P:=P) (R.tests hv)
  report := by
    rintro α D B G _ ⟨ι,hi,P,s,hv,_,rfl⟩
    exact Folio.AxisTests.reports (P:=P) (R.tests hv)
  initial := by
    intro α D B G hg
    obtain ⟨bg,C,s,hs,h,hv⟩ := R.start hg
    exact ⟨_,bg,⟨_,_,_,s,hv,C.axis_basics h hs,rfl⟩,h,fun hf => C.axis_cover h hs hf⟩
  solve := by
    rintro α D B G T H F u _ ht ⟨ι,hi,P,s,hv,hb,rfl⟩ hf
    obtain ⟨Q,t,hq,hp⟩ := R.solve ht hv hb hf
    exact ⟨_,⟨ι,hi,Q,t,hq,hp.basics ht hb,rfl⟩,fun f hf => hp f (Box.GermRing.mem hf)⟩
end AxisRegistry
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.AxisRegistry
section -- module Hilbert16.Flags.Intrinsic.Repoint
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
    (P : G.Folio ι) (v : B.X × B.Y → Point D.n (ι→ℂ)) (s : Filter (Point D.n (ι→ℂ)))
    {q : ℕ} {U : Tree D.n (ι→ℂ) q}
public def repoint : G.Folio ι := {P with view := v}
lemma repoint_self : P.repoint P.view = P := rfl
lemma repoint_fits : (P.repoint v).Fits U ↔ P.Fits U :=
  ⟨fun h => ⟨h.legal,h.checked⟩,fun h => ⟨h.legal,h.checked⟩⟩
lemma repoint_onAxis {V : Tree D.n (ι→ℂ) (D.n+1)} : (P.repoint v).OnAxis s V ↔ P.OnAxis s V :=
  and_congr (P.repoint_fits v) Iff.rfl
private lemma same_algebra (S T : B.GermRing) (h : S.ring=T.ring) : S=T := by
  cases S;cases T;cases h;rfl
variable {v} (he : P.view =ᶠ[B.nearby] v)
include he
theorem repoint_ring : (P.repoint v).axisRing s = P.axisRing s := by
  refine same_algebra _ _ (SetLike.ext fun f => ?_)
  constructor
  · rintro ⟨V,hV,h⟩
    exact ⟨V,(P.repoint_onAxis v s).mp hV,(he.fun_comp V.root).trans h⟩
  rintro ⟨V,hV,h⟩
  exact ⟨V,(P.repoint_onAxis v s).mpr hV,(he.symm.fun_comp V.root).trans h⟩
theorem repoint_tests (h : P.AxisTests s) : (P.repoint v).AxisTests s := by
  refine ⟨fun {U} {_} hu hr => h.real ((P.repoint_onAxis v s).mp hu) ((he.fun_comp U.root).trans hr),
    fun hu ho hc => h.controls ((P.repoint_onAxis v s).mp hu) ho hc⟩
end Hilbert16.Insertion.StateGraph.Folio
end
end -- module Hilbert16.Flags.Intrinsic.Repoint
section -- module Hilbert16.Flags.Intrinsic.AffineRecord
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α}
    {G : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
namespace Folio
public def firstCollection {M : ℝ} (hc : ((D.wide)).FreezeContext M (realCoords B.Y B.b) bg) : Collection (D:=D) bg where
  τ := PanelGate D.swell
  m := atTop
  regs := fun t => ((RealProfile.rawTriple (D.wide) bg (realCoords B.Y B.b) .empty RealProfile.starts (Profile.empty.ordinary (D.wide) bg)).register t).observed hc
  accepts := fun m => (RealProfile.rawTriple_first m).mono fun _ ht => Register.Fewer.observed_first hc ht
variable {M : ℝ} {V : G.FlatState}
theorem first_record (h : G.AxisGeometry (D.wide) bg (realCoords B.Y B.b) .empty RealProfile.starts (Profile.Columns.start (n:=D.n) (E:=B.Y)) V.view (RealProfile.axisFilter (D.wide) bg RealProfile.starts (realCoords B.Y B.b)))
    (hr : RealProfile.Readiness (D.wide) bg (realCoords B.Y B.b) .empty RealProfile.starts M) :
    start G bg (firstCollection hr.context) = (record h hr).repoint (G.pointAt (incline B.Y) Prod.snd) := by
  unfold start repoint record firstCollection
  simp only [Profile.Columns.embed_start]
theorem affine_start (h : G.AffineState) :
    ∃ (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ),G.Linked bg ∧
      RealProfile.axisFilter (D.wide) bg RealProfile.starts (realCoords B.Y B.b) ≤ ((D.wide)).interiorFilter bg (incline B.Y B.b) ∧
      ∃ (M : ℝ) (V : G.FlatState),
        G.AxisGeometry (D.wide) bg (realCoords B.Y B.b) .empty RealProfile.starts (Profile.Columns.start (n:=D.n) (E:=B.Y)) V.view (RealProfile.axisFilter (D.wide) bg RealProfile.starts (realCoords B.Y B.b)) ∧
        RealProfile.Readiness (D.wide) bg (realCoords B.Y B.b) .empty RealProfile.starts M := by
  obtain ⟨V⟩ := h.flat
  obtain ⟨bg,hb⟩ := V.linked
  obtain ⟨M,hM⟩ := ((D.wide)).exists_fixed
  exact ⟨bg,hb,FlatState.start_interior hb,M,V,V.geometry hb,
    RealProfile.Readiness.empty ⟨hM,hb.analytic,hb.symmetric⟩⟩
end Folio
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.AffineRecord
section -- module Hilbert16.Flags.MobileAction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
public inductive MobileValue : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.UniformAction (incline B.Y B.b) F g) : MobileValue (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | constant (c : ℂ) : MobileValue (fun _ => c)
  | real {f} (h : f ∈ G.chart.mobile.full) : MobileValue (Complex.ofReal ∘ f)
  | add {f g} (h : MobileValue f) (k : MobileValue g) : MobileValue (f+g)
  | mul {f g} (h : MobileValue f) (k : MobileValue g) : MobileValue (f*g)
  | congr {f g} (h : MobileValue f) (he : f =ᶠ[B.nearby] g) : MobileValue g
variable {G} {f : B.X × B.Y → ℂ}
lemma MobileValue.sum {I : Type} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.MobileValue (F i)) : G.MobileValue (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact MobileValue.constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))
lemma MobileValue.covered {β : Type} {E : System β} {J : Box} {H : StateGraph E J} {bh}
    (hf : G.MobileValue f) (hh : H.Linked bh) {p} (P : G.chart.Slide H bh p) :
    ∃ U, E.M.LocalSigned bh (incline J.Y J.b) U ∧
      U.root ∘ H.pointAt (incline J.Y) Prod.snd =ᶠ[J.nearby] f ∘ p := by
  induction hf with
  | @input F g h' =>
    obtain ⟨U,hU,he⟩ := hh.action_read P h'
    exact ⟨U,hU.signed,he⟩
  | constant c => exact hh.native_rep (Native.const _ _ c)
  | real h' =>
    obtain ⟨U,K,hj,hU,he⟩ := (Box.GermRing.mem h') hh P
    exact ⟨U,⟨K,hj,hU⟩,he⟩
  | add _ _ ih ik =>
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := ih
    obtain ⟨V,⟨K,hk,hv⟩,hf⟩ := ik
    refine ⟨U.plus V,⟨_,inter_mem hj hk,(hu.restrict inter_subset_left).plus (hv.restrict inter_subset_right)⟩,?_⟩
    rw [Tree.plus_root]
    exact he.add hf
  | mul _ _ ih ik =>
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := ih
    obtain ⟨V,⟨K,hk,hv⟩,hf⟩ := ik
    refine ⟨U.product V,⟨_,inter_mem hj hk,(hu.restrict inter_subset_left).product (hv.restrict inter_subset_right)⟩,?_⟩
    rw [Tree.product_root]
    exact he.mul hf
  | congr _ he ih =>
    obtain ⟨U,hU,hf⟩ := ih
    exact ⟨U,hU,hf.trans (he.comp_tendsto P.ambient)⟩
variable (hm : G.Motion)
include hm in
lemma Motion.velocity (v : B.X × B.Y) (p : Point D.n (ComplexSpace B.Y) →L[ℂ] ℂ) :
    G.MobileValue (fun x => p (fderiv ℝ (G.pointAt (incline B.Y) Prod.snd) x v)) := by
  let Y := ComplexSpace B.Y
  let ξ := (incline B.Y : B.Y → Y)
  let τ := (Prod.snd : B.X × B.Y → B.Y)
  have hz := eventually_all.mpr fun i : Fin (D.n+1) => (hm.recording.node_delta (fun e => hm.recording.monomial e 0) i.rev).analytic
  have ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x :=
    .of_forall fun _ => ((incline B.Y).analyticAt _).comp analyticAt_snd
  have hd (i) := hm.recording.derivative i v
  have hm (P : Y →L[ℂ] ℂ) : G.MobileValue (fun x => P (fderiv ℝ (ξ ∘ τ) x v)) := by
    let L := (incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y)
    change G.MobileValue (fun x => P (fderiv ℝ L x v))
    simp only [ContinuousLinearMap.fderiv]
    exact MobileValue.constant _
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.MobileValue (f j) :=
    MobileValue.mul (.real (hd j.rev)) (MobileValue.constant _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((MobileValue.sum Finset.univ fun i _ => hf i).add (hm P)).congr ?_
  filter_upwards [hz,ha] with x hz ha
  have hx := (hasFDerivAt_pi.mpr (fun j : Fin (D.n+1) =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hz j.rev).differentiableAt.hasFDerivAt)).prodMk ha.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (G.pointAt ξ τ) x v =
      (fun j => (Scales.diff (G.W.Z j.rev) v x:ℂ),fderiv ℝ (ξ ∘ τ) x v) :=
    congrArg (fun d : B.X × B.Y →L[ℝ] Point D.n Y => d v) hx.fderiv
  let t := fun j : Fin (D.n+1) => (Scales.diff (G.W.Z j.rev) v x:ℂ)
  have hu : (∑ j, t j • u j) = (t,0) := by
    ext j <;> simp [u,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  change _ = p (fderiv ℝ (G.pointAt ξ τ) x v)
  rw [he,show (t,fderiv ℝ (ξ ∘ τ) x v) = (∑ j, t j • u j) + (0,fderiv ℝ (ξ ∘ τ) x v) by rw [hu]; simp,
    map_add,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply]
  rfl
variable {H : StateGraph D B} (h : G.Approximates H bg)
include h
variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {g : ComplexSpace B.Y → ℂ}
theorem Approximates.mobile_analytic_input (hf : D.M.UniformAction (incline B.Y B.b) F g) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (F ∘ G.pointAt (incline B.Y) Prod.snd) x := by
  have ha := G.point_analytic
  filter_upwards [ha,h.action_analytic hf] with x hx hu
  exact hu.restrictScalars.comp hx
include hm in
theorem Approximates.mobile_diff_input (hf : D.M.UniformAction (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.MobileValue (StateGraph.slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := G.point_analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.MobileValue (Q i) :=
    (hm.velocity v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (MobileValue.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.action_analytic hf] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [StateGraph.slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]
theorem Approximates.mobile_hol (hf : G.MobileValue f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact h.mobile_analytic_input hf
  | constant _ => exact .of_forall fun _ => analyticAt_const
  | real h' => exact (Box.GermRing.analytic h').mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt
include hm
theorem Approximates.mobile_slope_mem (hf : G.MobileValue f) (v : B.X × B.Y) :
    G.MobileValue (StateGraph.slope f v) := by
  induction hf with
  | input hf => exact h.mobile_diff_input hm hf v
  | constant _ => exact (MobileValue.constant 0).congr (.of_forall fun _ => by simp [StateGraph.slope])
  | real h' =>
    refine (MobileValue.real (Box.GermRing.partials h' v)).congr ?_
    filter_upwards [Box.GermRing.analytic h'] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.mobile_hol hf,h.mobile_hol hg] with x hx hy
    simp only [Pi.add_apply,StateGraph.slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.mobile_hol hf,h.mobile_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,StateGraph.slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht
theorem Approximates.mobile_full {f : B.Scalar} (hf : G.MobileValue (Complex.ofReal ∘ f)) : f ∈ G.chart.mobile.full := by
  let P := fun f : B.Scalar => G.MobileValue (Complex.ofReal ∘ f)
  have ha (f : B.Scalar) (hf : P f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x :=
    (h.mobile_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
  refine Box.GermRing.closed (P := P) ?_ ha ?_ hf
  · intro f hf β E B H c hg a R
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := MobileValue.covered hf hg R
    exact ⟨U,J,hj,hu,he⟩
  intro f hf v
  refine (h.mobile_slope_mem hm hf v).congr ?_
  filter_upwards [ha f hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v
theorem Approximates.mobile_model {f : B.Scalar} {J : Set (ComplexSpace B.Y)} (P : D.M.Model bg J)
    (hj : J ∈ 𝓝 (incline B.Y B.b))
    (he : P.value ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    f ∈ G.chart.mobile.full :=
  h.mobile_full hm ((MobileValue.input (P.uniformAction hj)).congr he)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.MobileAction
section -- module Hilbert16.Flags.Intrinsic.Inputs
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B} {f : B.X × B.Y → ℂ}
lemma Source.mobile (hf : G.Source f) (hm : G.Motion) : G.MobileValue f := by
  induction hf with
  | input h => exact .input h
  | constant c => exact .constant c
  | real h => exact .real (hm.regular h)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih => exact ih.congr he
end Hilbert16.Insertion.StateGraph
namespace Hilbert16.Interior.Bridge
open Insertion Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
lemma regular_sourceRing {f : C.box.Scalar} (hf : C.weights.Regular f) :
    f ∈ (baseGraph C).sourceRing := by
  rw [← base_weight] at hf
  exact .real hf
public def sourceRings : Rings := ⟨fun C => (baseGraph C).sourceRing,@regular_sourceRing _ca⟩
theorem source_le_mobile : sourceRings.ring C ≤ mobileRings.ring C := by
  intro f hf
  have hm := StateGraph.motion_initial (System.total_start C)
  exact (StateGraph.linked_initial (System.total_start C)).approximates.mobile_full hm
    (StateGraph.Source.mobile hf hm)
lemma Atom.Channels.mobile {a : Atom} (h : a.Channels sourceRings) : a.Channels mobileRings := by
  intro n z C q hq l p
  obtain ⟨f,hf,he⟩ := h C q hq l p
  exact ⟨f,source_le_mobile C hf,he⟩
end Hilbert16.Interior.Bridge
end
end -- module Hilbert16.Flags.Intrinsic.Inputs
section -- module Hilbert16.Flags.Intrinsic.Fields
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Enlarges
open Flags Elimination
variable {α β : Type} {D : System α} {E : System β} {B J : Box}
  {G : StateGraph D B} {H : StateGraph E J} (P : G.Enlarges H) {R : J.GermRing}
lemma weight (a : Exponent (D.n+1)) :
    ∃ b : Exponent (E.n+1),G.W.monomial a ∘ P.old =ᶠ[J.nearby] H.W.monomial b := by
  classical
  let b := toLex (fun k : Fin (E.n+1) => ∑ i : Fin (D.n+1), if k = (P.index i.rev).rev then ofLex a i else 0)
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr fun i => P.scale i] with z hz
  apply congrArg (fun x : ℝ => Real.exp (-x))
  simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b,ofLex_toLex,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [comp_apply,Fin.rev_rev] using congrArg (ofLex a i * ·) (hz i.rev)
public structure Receives (R : J.GermRing) : Prop where
  operates : R.Operates
  ordinary : ∀ {g : J.Y → ℝ},AnalyticAt ℝ g J.b → g ∘ Prod.snd ∈ R.ring
  power : ∀ a,H.W.monomial a ∈ R.ring
  seeds : ∀ f ∈ G.seeds,f ∘ P.old ∈ R.ring
variable {P} (h : P.Receives R)
include h
lemma Receives.contains : G.chart.Contains (G.chart.inputs R P.old P.ambient) where
  operates := Chart.inputs_operate P.ambient h.operates
  ordinary hg := h.ordinary (hg.comp_of_eq (P.affine.analytic _) P.base)
  powers a := by
    obtain ⟨b,hb⟩ := P.weight a
    exact R.germ (h.power b) hb.symm
  seeds := h.seeds
theorem Receives.pull {f : B.Scalar} (hf : f ∈ G.chart.generated.full) : f ∘ P.old ∈ R.full := by
  obtain ⟨_,hd⟩ := P.old_affine.derivative
  exact Chart.generated_lift P.ambient P.old_affine.analytic hd h.contains hf
omit h in
lemma keep (P : G.Enlarges H) (h : ∀ f ∈ G.seeds,f ∘ P.old ∈ H.seeds) :
    P.Receives H.chart.generated :=
  ⟨H.chart.generates.operates,H.chart.generates.ordinary,H.chart.generates.powers,
    fun _ hf => H.chart.generates.seeds _ (h _ hf)⟩
end Hilbert16.Insertion.StateGraph.Enlarges
end
end -- module Hilbert16.Flags.Intrinsic.Fields
section -- module Hilbert16.Flags.Intrinsic.Changes
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags StateGraph
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
public def StateGraph.enlargeSub (σ : ℕ → ℕ) (hs : StrictMono σ) : G.Enlarges (G.sub σ hs) where
  first := ContinuousLinearMap.id ℝ _
  second := id
  fill := Prod.snd
  affine := .ident
  reshape := .snd
  inputs := tendsto_id
  base := rfl
  index := id
  nodes _ _ _ _ := rfl
  track := .rfl
public def Parameter.enlarge (P : Parameter) : G.Enlarges (P.graph G) where
  first := ContinuousLinearMap.id ℝ _
  second := Prod.fst
  fill := Prod.snd
  affine := .fst
  reshape := .snd
  inputs := tendsto_id
  base := rfl
  index := id
  nodes _ _ _ _ := rfl
  track := .rfl
lemma Parameter.generated (P : Parameter) {f : B.Scalar} (hf : f ∈ G.chart.generated.full) :
    f ∘ P.old B ∈ (P.graph G).chart.generated.full :=
  ((P.enlarge G).keep (fun u hu => ⟨u,hu,rfl⟩)).pull hf
variable {G} {w : ℕ → ℝ} (P : GraphLift G w)
public def GraphLift.enlarge : G.Enlarges P.graph where
  first := P.fst
  second := Prod.fst
  fill z := P.T.add.fill (z.2,z.1.2)
  affine := .fst
  reshape := (Affine.linear P.T.add.fill).comp (Affine.snd.pair (Affine.snd.comp Affine.fst))
  inputs := P.inputs
  base := rfl
  index := P.T.index
  nodes i x v y := by
    have he : P.T.old (x,P.T.add.fill (y,v.2)) = (G.free (P.fst x),y) :=
      Prod.ext (G.free.apply_symm_apply _).symm (P.T.add.project_fill _ _)
    change _ = P.E.node (P.T.index i) (x,P.T.add.fill (y,v.2))
    rw [← P.T.exact_node,comp_apply,P.R.exact_node,he]
  track := .rfl
lemma GraphLift.generated {f : B.Scalar} (hf : f ∈ G.chart.generated.full) :
    f ∘ P.old ∈ P.graph.chart.generated.full :=
  (P.enlarge.keep (fun u hu => ⟨u,hu,rfl⟩)).pull hf
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.Intrinsic.Changes
section -- module Hilbert16.Flags.Intrinsic.Restrict
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags Box.GermRing
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {A : B.Axis} (u : A.rest.Scalar) (H : StateGraph D A.rest) {F K : B.Scalar}
public def mark (s : Set B.Scalar) : StateGraph D B := { G with seeds := s }
public structure Restricts : Prop where
  first : H.free = G.free
  center : H.c = G.c
  state : H.state =ᶠ[A.rest.nearby] G.state ∘ A.plan u
  seeds : H.seeds = (fun f => f ∘ A.plan u) '' (G.chart.generated.full : Set B.Scalar)
variable {u H}
theorem restricts (k : A.RootGraph K u) : ∃ H : StateGraph D A.rest,G.Restricts u H := by
  have ht := G.target.comp k.plan_goes
  have ha := (k.plan_goes.eventually G.analytic).and k.plan_analytic
  obtain ⟨H,he,hc,hg⟩ := exists_state (J:=A.rest) G.free G.inputs G.total _ _ ht
    (ha.mono fun _ h => h.1.comp h.2)
  let s := (fun f => f ∘ A.plan u) '' (G.chart.generated.full : Set B.Scalar)
  exact ⟨H.mark s,he,hc,eventually_bind.mpr hg,rfl⟩
namespace Restricts
variable {G} (h : G.Restricts u H)
include h
lemma push : H.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u := by
  filter_upwards [h.state] with x hx
  exact Prod.ext (DFunLike.congr_fun h.first x.1) hx
theorem pull (k : A.RootGraph K u) (hk : K ∈ G.chart.generated.full)
    (hf : F ∈ G.chart.generated.full) : F ∘ A.plan u ∈ H.chart.generated.full := by
  apply Box.GermRing.pull G.chart.generates.operates hk k _ hf
  intro f hf
  exact H.chart.generates.seeds _ (show f ∘ A.plan u ∈ H.seeds by rw [h.seeds];exact ⟨f,hf,rfl⟩)
end Restricts
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Restrict
section -- module Hilbert16.Flags.Intrinsic.Trial
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Enlarges
open Elimination Flags
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {A : B.Axis} {u : A.rest.Scalar} {H : StateGraph D A.rest}
  {I : StateGraph E J} (V : H.Enlarges I)
public abbrev parameter (A : B.Axis) : Parameter := ⟨id,strictMono_id,fun _ => A.t,A.t,tendsto_const_nhds⟩
public def trialOrd (z : J.Y × ℝ) := A.read (V.second z.1,z.2)
public def trial (z : ((Parameter.box (parameter A) J)).X × ((Parameter.box (parameter A) J)).Y) : B.X × B.Y := (V.first z.1,V.trialOrd z.2)
public def sectionMap (u : A.rest.Scalar) (z : J.X × J.Y) : ((Parameter.box (parameter A) J)).X × ((Parameter.box (parameter A) J)).Y :=
  (z.1,z.2,u (V.old z))
lemma trial_section (x) : V.trial (V.sectionMap u x) = A.plan u (V.old x) := rfl
lemma trial_base : V.trialOrd (J.b,A.t) = B.b := by
  change A.read (V.second J.b,A.t) = _
  rw [V.base]
  exact A.read_coords _
lemma trial_affine : Affine V.trialOrd := by
  have ha : Affine A.read := ⟨A.e.toContinuousLinearMap,A.origin,fun _ => add_comm _ _⟩
  exact ha.comp ((V.affine.comp Affine.fst).pair Affine.snd)
lemma trial_linear : Affine V.trial :=
  ((Affine.linear V.first).comp Affine.fst).pair (V.trial_affine.comp Affine.snd)
lemma trial_goes : Tendsto V.trial ((Parameter.box (parameter A) J)).ranges B.ranges := by
  have h := (V.trial_affine.analytic (J.b,A.t)).continuousAt.tendsto
  rw [V.trial_base] at h
  exact (V.inputs.comp tendsto_fst).prodMk (h.comp tendsto_snd)
lemma center : V.fill (J.b,H.c) = I.c := by
  have : J.ranges.NeBot := J.hits.neBot
  have hh := (V.reshape.analytic (J.b,H.c)).continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds (H.target.comp V.goes))
  exact tendsto_nhds_unique (hh.congr' (V.track.filter_mono J.ranges_le_nearby).symm) I.target
public structure Restoration (G : StateGraph D B) (V : H.Enlarges I) where
  top : StateGraph E ((Parameter.box (parameter A) J))
  free : top.free = I.free
  same : top.c = I.c
  track : top.state =ᶠ[((Parameter.box (parameter A) J)).nearby] fun x => V.fill (x.2.1,G.state (V.trial x))
  larger : G.Enlarges top
  projects : larger.old = V.trial
lemma restoration (h : G.Restricts u H) : Nonempty (V.Restoration G) := by
  let f := fun x : ((Parameter.box (parameter A) J)).X × ((Parameter.box (parameter A) J)).Y => V.fill (x.2.1,G.state (V.trial x))
  have hb : Tendsto (fun x : ((Parameter.box (parameter A) J)).X × ((Parameter.box (parameter A) J)).Y => x.2.1) ((Parameter.box (parameter A) J)).ranges (𝓝 J.b) := (continuous_fst.tendsto _).comp tendsto_snd
  have ht : Tendsto f ((Parameter.box (parameter A) J)).ranges (𝓝 I.c) := by
    rw [← V.center,h.center]
    exact (V.reshape.analytic _).continuousAt.tendsto.comp (hb.prodMk_nhds (G.target.comp V.trial_goes))
  have hu : ∀ᶠ x in ((Parameter.box (parameter A) J)).ranges,AnalyticAt ℝ f x := by
    filter_upwards [V.trial_goes.eventually G.analytic] with x hx
    exact (V.reshape.analytic _).comp ((analyticAt_fst.comp analyticAt_snd).prod (hx.comp (V.trial_linear.analytic _)))
  obtain ⟨T,he,hc,hs⟩ := exists_state (J:=(Parameter.box (parameter A) J)) I.free I.inputs I.total f I.c ht hu
  have hT : T.state =ᶠ[((Parameter.box (parameter A) J)).nearby] f := eventually_bind.mpr hs
  let R : G.Enlarges T :=
    { first := V.first
      second := V.trialOrd
      fill w := V.fill (w.1.1,w.2)
      affine := V.trial_affine
      reshape := V.reshape.comp ((Affine.fst.comp Affine.fst).pair Affine.snd)
      inputs := V.inputs
      base := V.trial_base
      index := V.index
      nodes i x v y := by rw [← h.first,he];exact V.nodes i x v.1 y
      track := hT }
  exact ⟨⟨T,he,hc,hT,R,rfl⟩⟩
end Hilbert16.Insertion.StateGraph.Enlarges
end
end -- module Hilbert16.Flags.Intrinsic.Trial
section -- module Hilbert16.Flags.Intrinsic.Velocity
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
lemma Affine.velocity {a : X → Y} (h : Affine a) (q v : X) :
    fderiv ℝ a q v = a v - a 0 := by
  obtain ⟨p,c,hp⟩ := h
  rw [funext hp,(p.hasFDerivAt.add_const c).fderiv]
  simp
namespace Enlarges
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {A : B.Axis} {u : A.rest.Scalar} {H : StateGraph D A.rest}
  {I : StateGraph E J} (V : H.Enlarges I) {K : B.Scalar}
lemma trial_speed (x : ((Parameter.box (parameter A) J)).X × ((Parameter.box (parameter A) J)).Y) : fderiv ℝ V.trial x (0,0,1) = (0,A.dir) := by
  rw [V.trial_linear.velocity]
  change (V.first 0,A.origin+A.e (V.second 0,1)) - (V.first 0,A.origin+A.e (V.second 0,0)) = (0,A.e (0,1))
  apply Prod.ext
  · exact sub_self _
  change A.origin+A.e (V.second 0,1) - (A.origin+A.e (V.second 0,0)) = A.e (0,1)
  rw [add_sub_add_left_eq_sub,← map_sub]
  simp
lemma trial_simple (k : A.RootGraph K u) (hK : ∀ᶠ x in B.ranges,AnalyticAt ℝ K x) :
    ∃ c : ℝ,c ≠ 0 ∧ Tendsto (Scales.diff (K ∘ V.trial) (0,0,1)) ((Parameter.box (parameter A) J)).ranges (𝓝 c) := by
  obtain ⟨c,hc,h⟩ := k.derivative_limit hK
  refine ⟨c,hc,((h.mono_left B.ranges_le_nearby).comp V.trial_goes).congr' ?_⟩
  filter_upwards [V.trial_goes.eventually hK] with x hx
  simp only [comp_apply,Scales.diff,fderiv_comp x hx.differentiableAt (V.trial_linear.analytic x).differentiableAt,
    ContinuousLinearMap.comp_apply,V.trial_speed]
lemma section_goes (k : A.RootGraph K u) : Tendsto (V.sectionMap u) J.ranges ((Parameter.box (parameter A) J)).ranges :=
  tendsto_fst.prodMk (tendsto_snd.prodMk_nhds (k.limit.comp V.goes))
lemma section_near (k : A.RootGraph K u) : Tendsto (V.sectionMap u) J.nearby ((Parameter.box (parameter A) J)).nearby := by
  apply Box.nearby_map (V.section_goes k)
  filter_upwards [V.goes.eventually k.analytic] with x hx
  exact continuousAt_fst.prodMk (continuousAt_snd.prodMk (hx.comp (V.old_affine.analytic x)).continuousAt)
lemma Restoration.section_state (T : V.Restoration G) (h : G.Restricts u H) (k : A.RootGraph K u) :
    I.state =ᶠ[J.nearby] T.top.state ∘ V.sectionMap u := by
  filter_upwards [V.track,V.ambient.eventually h.state,(V.section_near k).eventually T.track] with x hx hg ht
  exact hx.trans ((congrArg (fun z => V.fill (x.2,z)) hg).trans ht.symm)
end Enlarges
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Velocity
section -- module Hilbert16.Flags.Intrinsic.Replay
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags Box.GermRing
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {A : B.Axis} {u : A.rest.Scalar} {H : StateGraph D A.rest}
  {I : StateGraph E J} (V : H.Enlarges I) {K : B.Scalar}
lemma Enlarges.Restoration.pivot (T : V.Restoration G) (h : G.Restricts u H)
    (k : A.RootGraph K u) (hK : ∀ᶠ x in B.ranges,AnalyticAt ℝ K x) :
    I.RealPivot (Enlarges.parameter A) T.top (K ∘ V.trial) (u ∘ V.old) where
  free := T.free.symm
  center := T.same.symm
  state := T.section_state V h k
  limit := k.limit.comp V.goes
  analytic := (V.goes.eventually k.analytic).mono fun _ hu => hu.comp (V.old_affine.analytic _)
  zero := k.zero.comp_tendsto V.ambient
  base := k.base.comp V.trial_goes
  simple := V.trial_simple k hK
namespace Protocol
variable (F : Protocol)
public def Replays (G : StateGraph D B) :=
  ∀ {γ : Type} {T : System γ} {C : Box} {I : StateGraph T C} (P : G.Enlarges I),
    ∃ R,F.valid I R ∧ P.Receives R
lemma receives {P : G.Enlarges I} {R : J.GermRing} (h : F.valid I R)
    (hs : ∀ f ∈ G.seeds,f ∘ P.old ∈ R.ring) : P.Receives R :=
  ⟨F.operates h,F.ordinary h,F.power h,hs⟩
variable {F} (h : F.Replays G)
include h
theorem Replays.report : G.Reports G.chart.generated := by
  obtain ⟨R,hr,hp⟩ := h (Enlarges.self G)
  exact fun {_} hf => F.report hr (hp.pull hf)
lemma Replays.change (P : G.Enlarges I) (hs : ∀ f ∈ I.seeds,∃ g ∈ G.seeds,g ∘ P.old = f) :
    F.Replays I := by
  intro γ T C H V
  obtain ⟨R,hr,hp⟩ := h (P.append V)
  refine ⟨R,hr,F.receives hr ?_⟩
  rintro f hf
  obtain ⟨g,hg,rfl⟩ := hs _ hf
  exact hp.seeds _ hg
theorem Replays.restrict (v : G.Restricts u H) (k : A.RootGraph K u) (hK : K ∈ G.chart.generated.full) :
    F.Replays H := by
  intro γ T C I V
  obtain ⟨S⟩ := V.restoration v
  obtain ⟨R,hr,hp⟩ := h S.larger
  have hk := hp.pull hK
  rw [S.projects] at hk
  have hd := S.pivot V v k ((Box.GermRing.analytic hK).filter_mono B.ranges_le_nearby)
  obtain ⟨Q,hq,hu⟩ := F.solve hd hr hk
  refine ⟨Q,hq,F.receives hq ?_⟩
  rw [v.seeds]
  rintro _ ⟨f,hf,rfl⟩
  have he := hp.pull hf
  rw [S.projects] at he
  exact hu _ he
end Protocol
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Replay
section -- module Hilbert16.Flags.Intrinsic.Horizontal
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α E : Type} {B : Box} {D : System α} {G : StateGraph D B} {R : B.GermRing}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : B.Scalar} (v : B.X)
lemma analytic_horizontal (q : B.X × B.Y) (t : ℝ) : AnalyticAt ℝ (horizontal v q) t :=
  (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod analyticAt_const
lemma TraceOnBlur.shift {g : B.X × B.Y → E} (P : TraceOnBlur (B:=B) g) :
    ∀ᶠ y in 𝓝 B.b,(∀ᶠ z in alongFree B y,AnalyticAt ℝ (P.value ∘ horizontal v z.1) z.2) ∧
      ∃ c,Tendsto (P.value ∘ uncurry (horizontal v)) (alongFree B y) (𝓝 c) := by
  filter_upwards [B.blur_near P.analytic,P.limit] with y ha hb
  have h := horizontal_blur v y
  obtain ⟨c,hc⟩ := hb
  exact ⟨(h.eventually ha).mono (fun z hz => hz.comp_of_eq (analytic_horizontal v z.1 z.2) rfl),c,hc.comp h⟩
lemma Reports.state_trace (h : G.Reports R) (hs : ∀ p : D.box.Y →L[ℝ] ℝ,p ∘ G.state ∈ R.full) :
    Nonempty (TraceOnBlur (B:=B) G.state) := by
  let p (i : D.f.ordinary) : D.box.Y →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let T (i) := (h.trace (hs (p i)) (((p i).continuous.tendsto _).comp G.target)).some
  refine ⟨⟨fun x i => (T i).value x,?_,?_,?_⟩⟩
  · exact (eventually_all.mpr fun i => (T i).reads).mono (fun _ he => funext he)
  · exact (eventually_all.mpr fun i => (T i).analytic).mono (fun _ he => AnalyticAt.pi he)
  filter_upwards [eventually_all.mpr fun i => (T i).limit] with y h
  choose c hc using h
  exact ⟨c,tendsto_pi_nhds.mpr hc⟩
variable (T : TraceOnBlur (B:=B) G.state)
public def TraceOnBlur.lifted (w : (B.X × B.Y) × ℝ) := (G.free (w.1.1 + w.2 • v),T.value (horizontal v w.1 w.2))
lemma TraceOnBlur.lifted_last (w) :
    D.W.Z (Fin.last D.n) (T.lifted v w) = D.W.Z (Fin.last D.n) (G.span v w) := by
  change D.node (Fin.last D.n).rev _ = D.node (Fin.last D.n).rev _
  rw [Fin.rev_last,D.free_node D.M.zero_free]
  rfl
lemma TraceOnBlur.growth {a : Exponent (D.n+1)} (ha : a < 0) {y : B.Y} {c : D.box.Y}
    (hc : Tendsto (T.value ∘ uncurry (horizontal v)) (alongFree B y) (𝓝 c))
    {s : (B.X × B.Y) × ℝ → ℝ} {k : ℝ} (hs : Tendsto s (alongFree B y) (𝓝 k)) (hk : k ≠ 0) :
    ∀ᶠ w in alongFree B y,G.W.Z (Fin.last D.n) w.1 ≤ |D.W.monomial a (T.lifted v w)*s w| := by
  have hv : Tendsto (T.lifted v) (alongFree B y) (D.box.drift ×ˢ 𝓝 c) := (G.span_drift v y).prodMk hc
  have ht := ((D.thickScales.outgrows_last ha c).comp hv).atTop_mul_pos (abs_pos.mpr hk) hs.abs
  filter_upwards [G.span_last_large v y,ht.eventually_ge_atTop 2] with w hw ht
  rw [abs_mul,abs_of_pos (D.W.pos _ _)]
  refine hw.2.trans ?_
  change 2 ≤ D.W.monomial a (T.lifted v w) / D.W.Z (Fin.last D.n) (T.lifted v w) * |s w| at ht
  rwa [T.lifted_last v,div_mul_eq_mul_div,le_div_iff₀ hw.1] at ht
lemma Reports.directional_order (h : G.Reports R) (T : TraceOnBlur (B:=B) G.state)
    (hf : f ∈ R.full) (hb : B.BoundedValues f) (S : G.Seam (Scales.diff f (v,0))) : 0 ≤ S.index := by
  by_contra! hn
  obtain ⟨_,_,ht⟩ := (h.asymptotic hf).bounded hb
  obtain ⟨P⟩ := h.trace hf ht.self_of_nhds
  let U := fun q => P.value ∘ horizontal v q
  let H := fun q t => D.W.monomial S.index (T.lifted v (q,t)) * S.value (horizontal v q t)
  have he : ∀ᶠ q in B.ranges,deriv (U q) =ᶠ[𝓝 0] H q := by
    filter_upwards [eventually_bind.mp S.reads,eventually_bind.mp P.reads,eventually_bind.mp T.reads,
      eventually_bind.mp (Box.GermRing.analytic hf)] with q hs hp hr ha
    have hu := horizontal_zero v q
    have hU : U q =ᶠ[𝓝 (0:ℝ)] f ∘ horizontal v q := hu.eventually hp
    filter_upwards [hU.deriv,hu.eventually hs,hu.eventually hr,hu.eventually ha] with t he hs hr ha
    rw [he,(ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (deriv_horizontal v q t)).deriv]
    have hd : T.lifted v (q,t) = G.push (horizontal v q t) := Prod.ext rfl hr
    change _ = D.W.monomial S.index (T.lifted v (q,t)) * S.value (horizontal v q t)
    rw [hd,hs,Scales.normalize,Pi.div_apply,G.mono,comp_apply,mul_div_cancel₀ _ (D.W.pos _ _).ne']
    rfl
  apply S.nonzero
  filter_upwards [P.shift v,T.shift v,B.blur_near S.analytic,S.limit,Box.ordinary_near he] with y hP hT hS hL he
  have : (B.free ×ˢ 𝓝 y).NeBot := (B.hx.prodMk (tendsto_const_nhds (x:=y))).neBot
  by_contra hk
  have hL := hL.comp (horizontal_blur v y)
  obtain ⟨c,hc⟩ := hT.2
  obtain ⟨a,ha⟩ := hP.2
  have hh : ∀ᶠ w in alongFree B y,AnalyticAt ℝ (H w.1) w.2 := by
    filter_upwards [hT.1,(horizontal_blur v y).eventually hS] with w ht hs
    have he := analytic_horizontal v w.1 w.2
    have hd : AnalyticAt ℝ (fun t => T.lifted v (w.1,t)) w.2 :=
      ((G.free.analyticAt _).comp (analyticAt_fst.comp he)).prod ht
    exact ((D.W.analytic_monomial (fun i => (D.spec i.rev).1 _) _).comp hd).mul (hs.comp_of_eq he rfl)
  exact slope_contradiction (f:=U) (g:=H) hP.1 hh he ha (G.W.grows y _) (T.growth v hn hc hL hk)
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Horizontal
section -- module Hilbert16.Flags.Intrinsic.Slope
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B} {R : B.GermRing} (h : G.Reports R)
  (ho : ∀ g : B.Y → ℝ,AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ R.full)
  (hs : ∀ p : D.box.Y →L[ℝ] ℝ,p ∘ G.state ∈ R.full)
  {f : B.Scalar} (hf : f ∈ R.full) (hb : B.BoundedValues f)
include h ho hf in
lemma Reports.differentiated : G.W.Differentiated f :=
  ⟨(Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby,fun _ ha k v =>
    h.asymptotic (R.full.sub_mem (jet hf k v) (ho _ (axial_analytic ha k v)))⟩
include h hs hf hb in
lemma Reports.limit_free (v : B.X) : ∃ c,Tendsto (Scales.diff f (v,0)) B.ranges (𝓝 c) := by
  rcases h (partials hf (v,0)) with he|⟨⟨S⟩⟩
  · exact ⟨0,tendsto_const_nhds.congr' (he.filter_mono B.ranges_le_nearby).symm⟩
  rcases (h.directional_order v (h.state_trace hs).some hf hb S).eq_or_lt with h₀|hp
  · have ht := S.first.limit.self_of_nhds
    change 0 = S.first.order at h₀
    rw [← h₀,Scales.normalize_zero] at ht
    exact ⟨_,ht⟩
  exact ⟨0,(S.first.small hp).self_of_nhds⟩
include h ho hs hf hb
theorem Reports.partial_limit (v : B.X × B.Y) : ∃ c, Tendsto (Scales.diff f v) B.ranges (𝓝 c) := by
  obtain ⟨c,hc⟩ := h.limit_free hs hf hb v.1
  obtain ⟨g,_,hg⟩ := (h.differentiated ho hf).bounded hb
  have hu : Tendsto (Scales.diff f (0,v.2)) B.ranges (𝓝 (axial g 1 v.2 B.b)) :=
    (hg.jets 1 v.2).congr' (hg.analytic.mono fun w hw => Scales.jet_one_eq_diff hw.differentiableAt _)
  refine ⟨_,(hc.add hu).congr' (.of_forall fun w => ?_)⟩
  unfold Scales.diff
  rw [← map_add]
  simp
theorem Reports.derivative_limit : ∃ T, Tendsto (fderiv ℝ f) B.ranges (𝓝 T) := by
  let X := B.X × B.Y
  let b := Module.finBasis ℝ X
  let a := fun i => ContinuousLinearMap.smulRightL ℝ X ℝ (b.coord i).toContinuousLinearMap
  have he : fderiv ℝ f = fun z => ∑ i, a i (Scales.diff f (b i) z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change fderiv ℝ f z v = ∑ i, b.repr v i • fderiv ℝ f z (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [he]
  choose c hc using fun i => h.partial_limit ho hs hf hb (b i)
  exact ⟨∑ i, a i (c i),tendsto_finsetSum _ (fun i _ => ((a i).continuous.tendsto _).comp (hc i))⟩
theorem Reports.slope : BoundedSlope B.ranges f := by
  obtain ⟨T,hT⟩ := h.derivative_limit ho hs hf hb
  exact ⟨((Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby).mono fun _ hx => hx.differentiableAt,
    ‖T‖+1,by positivity,hT.norm.eventually_le_const (lt_add_one _)⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Slope
section -- module Hilbert16.Flags.Intrinsic.State
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
namespace StateGraph
public def Carries (G : StateGraph D B) := ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ G.chart.generated.full
lemma Carries.recording (h : G.Carries) : G.Recording G.chart.generated :=
  ⟨h,G.chart.generates.operates,fun e => G.chart.generates.powers e⟩
theorem Carries.composition {I : Type} [Fintype I] (h : G.Carries) {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ G.chart.generated.full := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply (R := G.chart.generated.complete) (Operates.complete G.chart.generates.operates) (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := G.chart.generates.read (p₁.analyticAt _)
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ G.chart.generated.full :=
    operation G.chart.generates.operates (fun i => h.recording.monomial (s i))
      (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine Box.GermRing.congr (G.chart.generated.full.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp
theorem Carries.regular (h : G.Carries) {f : B.Scalar} (hf : G.W.Regular f) : f ∈ G.chart.generated.full := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine Box.GermRing.congr ?_ he
  rw [Scales.generated_eq_sum]
  exact G.chart.generated.full.sum_mem (fun i _ => G.chart.generated.full.mul_mem
    (h.recording.monomial _) (h.composition A.pos (ht i)))
end StateGraph
lemma StateGraph.carries_initial (ht : D.Total) (s : Set D.box.Scalar) : ((StateGraph.initial D ht).mark s).Carries :=
  fun p => ((StateGraph.initial D ht).mark s).chart.generates.read (p.analyticAt _)
lemma StateGraph.Carries.sub (h : G.Carries) (σ : ℕ → ℕ) (hs : StrictMono σ) : (G.sub σ hs).Carries := by
  intro p
  change p ∘ G.state ∈ (G.chart.sub σ hs).generated.full
  rw [Chart.generated_sub]
  exact h p
lemma Parameter.carries (P : Parameter) (h : G.Carries) : (P.graph G).Carries :=
  fun p => P.generated G (h p)
lemma StateGraph.Carries.restrict {E : Box} {H : StateGraph D E} {e : E.X × E.Y → B.X × B.Y}
    (h : G.Carries) (he : H.push =ᶠ[E.nearby] G.push ∘ e)
    (hp : ∀ f ∈ G.chart.generated.full, f ∘ e ∈ H.chart.generated.full) : H.Carries :=
  fun p => Box.GermRing.congr (hp _ (h p)) (he.symm.fun_comp (p ∘ Prod.snd))
theorem GraphLift.carries {w} (P : GraphLift G w) (h : G.Carries) : P.graph.Carries := by
  intro p
  let q := p.comp P.T.add.fill
  let u := q.comp (ContinuousLinearMap.inl ℝ D.box.Y P.T.add.Extra)
  let v := q.comp (ContinuousLinearMap.inr ℝ D.box.Y P.T.add.Extra)
  let y := v.comp (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra)
  have hu := P.generated (h u)
  have hv := P.graph.chart.generates.read (y.analyticAt _)
  refine Box.GermRing.congr (P.graph.chart.generated.full.add_mem hu hv) (.of_forall fun z => ?_)
  change q (G.state (P.old z),0) + q (0,z.2.2) = q (G.state (P.old z),z.2.2)
  rw [← map_add]
  simp
theorem GraphLift.generated_width {L : HitFloor} (P : GraphLift G (Reexpansion.clock L)) (h : G.Carries) :
    P.liftWidth ∈ P.graph.chart.generated.full :=
  (P.carries h).recording.exponential (P.E.W.forms.neg_mem P.T.log_form)
end Hilbert16.Insertion
end
end -- module Hilbert16.Flags.Intrinsic.State
section -- module Hilbert16.Flags.Intrinsic.Valid
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Protocol
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {F : Protocol} {f K : B.Scalar}
public structure Good (F : Protocol) (G : StateGraph D B) : Prop where
  carries : G.Carries
  replay : F.Replays G
variable (h : F.Good G)
namespace Good
include h
lemma sub (σ : ℕ → ℕ) (hs : StrictMono σ) : F.Good (G.sub σ hs) :=
  ⟨h.carries.sub σ hs,Replays.change h.replay (G.enlargeSub σ hs) (fun f hf => ⟨f,hf,rfl⟩)⟩
lemma parameter (P : Parameter) : F.Good (P.graph G) :=
  ⟨P.carries h.carries,Replays.change h.replay (P.enlarge G) (fun _ hf => hf)⟩
lemma width {w} (P : GraphLift G w) : F.Good P.graph :=
  ⟨P.carries h.carries,Replays.change h.replay P.enlarge (fun _ hf => hf)⟩
lemma restrict {A : B.Axis} {H : StateGraph D A.rest} {u : A.rest.Scalar}
    (v : G.Restricts u H) (k : A.RootGraph K u) (hk : K ∈ G.chart.generated.full) : F.Good H :=
  ⟨h.carries.restrict v.push (fun _ hf => v.pull k hk hf),Replays.restrict h.replay v k hk⟩
lemma inverse (hf : f ∈ G.chart.generated.full) (hs : B.Stable f) : f⁻¹ ∈ G.chart.generated.full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G:=f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨g,_,hg⟩ := (Reports.asymptotic (Replays.report h.replay) hf).bounded hb
  have : B.slices.NeBot := by unfold Box.slices;infer_instance
  have he := tendsto_nhds_unique ht (hg.self_of_nhds.comp (B.slice_limit B.b))
  have ha := (Box.GermRing.analytic hf).filter_mono B.ranges_le_nearby
  exact Box.GermRing.inverse G.chart.generates.operates hf
    (Box.tendsto_nearby hg.self_of_nhds (ha.mono fun _ hx => hx.continuousAt)) (he ▸ hc)
theorem slope (hf : f ∈ G.chart.generated.full) (hb : B.BoundedValues f) : BoundedSlope B.ranges f :=
  Reports.slope (Replays.report h.replay) (fun _ ha => G.chart.generates.read ha) h.carries hf hb
theorem tame : G.Tame := by
  let b := Module.finBasis ℝ D.box.Y
  let a := fun i => (b.coord i).toContinuousLinearMap
  have hu (i) : BoundedSlope B.ranges (a i ∘ G.state) :=
    h.slope (h.carries _) (Box.bounded_of_limit (((a i).continuous.tendsto _).comp G.target))
  have hs (s : Finset (Fin (Module.finrank ℝ D.box.Y))) :
      BoundedSlope B.ranges (fun w => ∑ i ∈ s,a i (G.state w) • b i) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact BoundedSlope.linear (0 : B.X × B.Y →L[ℝ] D.box.Y)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have ht := (hu i).map ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
      exact (ht.pair ih).map (ContinuousLinearMap.fst ℝ D.box.Y D.box.Y + ContinuousLinearMap.snd ℝ D.box.Y D.box.Y)
  have he : (fun w => ∑ i,a i (G.state w) • b i) = G.state := funext fun w => b.sum_repr _
  change BoundedSlope B.ranges G.state
  rw [← he]
  exact hs Finset.univ
end Good
end Hilbert16.Insertion.StateGraph.Protocol
end
end -- module Hilbert16.Flags.Intrinsic.Valid
section -- module Hilbert16.Flags.Intrinsic.Rules
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Protocol
open Flags Elimination
variable (F : Protocol)
public def rules : GraphRules where
  algebra C := C.generated.full
  good := F.Good
  ordinary G _ _ hg := G.chart.generates.read hg
  subseq G h σ hs := ⟨h.sub σ hs,Chart.generated_sub (C:=G.chart) σ hs⟩
  analytic _ _ _ hf := (Box.GermRing.analytic hf).filter_mono (Box.ranges_le_nearby _)
  jet _ _ _ hf k v := Box.GermRing.jet hf k v
  normalize _ h _ hf e := h.carries.recording.normalize hf e
  order _ h _ hf := Reports.order (Replays.report h.replay) hf
  lower G h _ hf A m C := by
    have hk := Box.GermRing.jet hf (m-1) A.dir
    have k := A.root_contact C
    obtain ⟨H,v⟩ := G.restricts k
    exact ⟨H,h.restrict v k hk,v.center,v.push,fun _ hf => v.pull k hk hf⟩
theorem differential : F.rules.Differential where
  partials := by
    intro B f h v
    cases h with
    | intro G hg hf => exact .intro G hg (Box.GermRing.partials hf v)
  inv := by
    intro B f h hs
    cases h with
    | intro G hg hf => exact .intro G hg (Good.inverse hg hf hs)
theorem parameters : F.rules.Parameters :=
  fun G hg P => ⟨Good.parameter hg P,fun _ hf => P.generated G hf⟩
theorem widthRules : F.rules.WidthRules where
  tame _ h := Good.tame h
  germ hf he := Box.GermRing.congr hf he
  slope := by
    intro B f h hb
    cases h with
    | intro G hg hf => exact Good.slope hg hf hb
  insert _ h _ P := ⟨Good.width h P,P.generated_width (Good.carries h),fun _ hf => P.generated hf⟩
end Hilbert16.Insertion.StateGraph.Protocol
end
end -- module Hilbert16.Flags.Intrinsic.Rules
section -- module Hilbert16.Flags.Intrinsic.Start
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} {s : Set B.Scalar}
public def Enlarges.unmark (P : (G.mark s).Enlarges H) : G.Enlarges H :=
  ⟨P.first,P.second,P.fill,P.affine,P.reshape,P.inputs,P.base,P.index,P.nodes,P.track⟩
public abbrev supplied (G : StateGraph D B) := G.mark ↑G.sourceRing
lemma Linked.source_supplied {bg} (h : G.Linked bg) : G.sourceRing ≤ G.supplied.chart.generated.full :=
  h.source_full (fun _ hf => G.supplied.chart.generates.seeds _ hf)
lemma Protocol.replays_affine (F : Protocol) (h : G.AffineState) : F.Replays G.supplied := by
  intro β E J H P
  let V := P.unmark
  obtain ⟨R,bg,hr,hh,hc⟩ := F.initial (V.affine_state h)
  obtain ⟨Q⟩ := V.covered
  exact ⟨R,hr,F.receives hr (fun _ hf => hc (Source.covered hf hh Q))⟩
theorem Protocol.good_initial (F : Protocol) (ht : D.Total) :
    F.Good (StateGraph.initial D ht).supplied :=
  ⟨carries_initial ht _,F.replays_affine ⟨ContinuousLinearMap.id ℝ _,0,.of_forall (fun _ => (add_zero _).symm)⟩⟩
end Hilbert16.Insertion.StateGraph
end
end -- module Hilbert16.Flags.Intrinsic.Start
section -- module Hilbert16.Insertion.Stretch
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Insertion.Controls
open Elimination
variable {ι : Type} {l : Filter ι} {L U : Floor l}
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {K : ι → X →L[ℝ] Y} {J : ι → X →L[ℝ] Z}
theorem transfer (h : Controls L K J) (hl : U.Visible L.r) : Controls U K J := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha.transfer hl,he⟩
theorem sub {H : ι → X →L[ℝ] Z} (h : Controls L K J) (k : Controls L K H) :
    Controls L K (fun i => J i - H i) :=
  (h.pair k).linear (ContinuousLinearMap.fst ℝ Z Z - ContinuousLinearMap.snd ℝ Z Z)
theorem scalar {a : ι → ℝ} (h : Controls L K J) (ha : L.Moderate a) :
    Controls L K (fun i => a i • J i) :=
  h.post (ha.scalar (Floor.moderate_const (ContinuousLinearMap.id ℝ Z)))
variable (p : X →L[ℝ] Y) (t : X →L[ℝ] ℝ) (q : Y × ℝ →L[ℝ] X)
  (A : ι → Y →L[ℝ] Z) (B : ι → Y →L[ℝ] ℝ) (r : ι → ℝ)
public def triangular (i : ι) := ((A i).comp p).prod (r i • t + (B i).comp p)
theorem stretch (hq : ∀ x, q (p x,t x) = x)
    (ha : Controls L A (fun _ => ContinuousLinearMap.id ℝ Y)) (hb : L.Moderate B) (hr : L.Visible r) :
    Controls L (triangular p t A B r) (fun _ => ContinuousLinearMap.id ℝ X) := by
  let F := fun i => (A i).comp p
  let G := fun i => r i • t + (B i).comp p
  have hp : Controls L (triangular p t A B r) (fun _ => p) := ha.recover (fst F G)
  have ht : Controls L (triangular p t A B r) (fun _ => t) := by
    have he := (snd (L := L) F G).sub (hp.post hb)
    refine (he.scalar hr.inverse).congr .rfl ?_
    filter_upwards [hr.nonzero] with i hi
    change (r i)⁻¹ • (r i • t + (B i).comp p - (B i).comp p) = t
    rw [add_sub_cancel_right,inv_smul_smul₀ hi]
  exact hp.reconstruct ht q (Eventually.of_forall fun _ => hq)
end Hilbert16.Insertion.Controls
end
end -- module Hilbert16.Insertion.Stretch
section -- module Hilbert16.Insertion.Lower
noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {K : GraphRules}
theorem GraphRules.Signed.weight {f : B.Scalar} (h : K.Signed B f) (a : Exponent B.n) :
    K.Signed B (B.W.monomial a) := by
  cases h with
  | intro G hg _ => exact .intro G hg (K.weight hg a)
namespace Lower
variable (I : K.conditioned.Image S) (h : ∃ L : HitFloor, L.Visible S.mass)
public def massFloor : HitFloor := ⟨fun i => |S.mass i|,h.choose_spec.nonzero.mono fun _ hi => abs_pos.mpr hi,
  by simpa only [abs_zero] using (show Tendsto S.mass atTop (𝓝 0) from S.C.mass_limit.comp A.rest.hits).abs⟩
theorem visible : (massFloor h).Visible S.mass := ⟨1,1,one_pos,Eventually.of_forall fun _ => by simp [massFloor]⟩
theorem conditioned : Conditioned I.R (massFloor h) := (I.valid.2 _ (visible h)).1
include h in
theorem signed (hs : K.Placed S) : K.Signed I.D I.chart.width := by
  have hg := (I.valid.2 _ (visible h)).2 (K.mass Conditioned.records S hs).1
  obtain ⟨a,ha⟩ := I.width
  rw [ha]
  exact hg.weight a
include h in
theorem localChart (hs : K.Placed S) : I.chart.LocalChart := by
  have he := (signed I h hs).differentiated.analytic
  constructor
  · rw [I.forward]; exact I.R.cont.and ((I.D.box.hits.eventually he).mono fun _ ht => ht.continuousAt)
  rw [I.forward]; exact I.R.unique
variable {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {U : HitFloor}
  (hv : U.Visible (I.chart.widths ∘ σ))
include hv hσ
theorem reads_mass : U.Visible ((massFloor h).r ∘ I.R.σ ∘ σ) := by
  have he := (Floor.visible_of_limit (D := U) (I.chart.unit_ratio.comp hσ) I.chart.positive.ne').mul
    (hv.pow (2*m.factorial))
  refine he.of_le (Eventually.of_forall fun i => ?_)
  have hn : I.chart.widths (σ i) ≠ 0 := (I.chart.width_pos _).ne'
  change ‖S.mass (I.chart.σ (σ i)) / I.chart.widths (σ i)^_ * I.chart.widths (σ i)^_‖ ≤ ‖|S.mass (I.R.σ (σ i))|‖
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn),I.index,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs]
include h hσ in
theorem inverse_bound : Controls U (fderiv ℝ I.chart.forward ∘ I.D.box.atHit ∘ σ)
    (fun _ => ContinuousLinearMap.id ℝ _) := by
  rw [I.forward]
  exact ((conditioned I h).inverse.pull hσ).transfer (reads_mass I h hσ hv)
end Lower
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Lower
section -- module Hilbert16.Insertion.CoreRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags Implicit
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set P} {K : P × E → E} {A : E →L[ℝ] E} {x : E} {r : ℝ} {l : Filter P}
theorem root_inverse (H : RootBox U K A x r) {z : P} (hz : z ∈ U) :
    ‖Ring.inverse (ds K (z,H.root z))‖ ≤ 2*‖A‖ := by
  let J := ds K (z,H.root z)
  have hu := H.sheet.regular z hz
  have hv := Metric.ball_subset_closedBall (H.spec hz).1
  have hk := ds_eq (H.analytic z hz _ hv).differentiableAt
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hd := (H.localNewton z hz).linear_bound hv (Ring.inverse J v)
  rw [← hk] at hd
  have he : J (Ring.inverse J v) = v := DFunLike.congr_fun (Ring.mul_inverse_cancel J hu) v
  change ‖Ring.inverse J v‖ ≤ 2*‖A (J (Ring.inverse J v))‖ at hd
  rw [he] at hd
  exact hd.trans ((mul_le_mul_of_nonneg_left (A.le_opNorm _) (by positivity)).trans_eq (mul_assoc _ _ _).symm)
theorem root_along (H : RootBox U K A x r) {v : P → ℝ} (hu : U ∈ l) (hv : Tendsto v l atTop) :
    RegularAlong l v id K H.root := by
  constructor
  · filter_upwards [hu] with p hp
    filter_upwards [H.openSet.eventually_mem hp] with q hq
    exact ⟨(H.openSet.eventually_mem hq).mono fun _ h => (H.spec h).2,
      (H.analytic_root q hq).differentiableAt,
      (H.analytic q hq _ (Metric.ball_subset_closedBall (H.spec hq).1)).differentiableAt,
      H.sheet.regular q hq⟩
  apply Rate.bounded hv
  filter_upwards [hu] with p hp
  exact root_inverse H hp
private theorem same_jets {ι : Type} {l : Filter ι} {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ι → X} {v : ι → ℝ} {f g : X → F} {k : ℕ}
    (h : Implicit.Jets l v 0 x x k f g) : Implicit.Jets l v 0 x x k f f := by
  induction k generalizing F with
  | zero => exact Compared.same h.value.left
  | succ k ih => exact ⟨Compared.same h.value.left,h.2.1,h.2.1,ih h.2.2.2⟩
theorem Core.root (H : RootBox U K A x r) (hu : U ∈ l) (ht : Tendsto H.root l (𝓝 x))
    (h : Core (l ×ˢ 𝓝 x) K) : Core l H.root := by
  apply Core.of_rates
  · filter_upwards [hu] with z hz
    exact H.analytic_root z hz
  intro p hp v hv k
  have hb : Rate p v 0 H.root := Rate.bounded hv
    ((ht.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))
  cases k with
  | zero => exact hb
  | succ k =>
    have hs := root_along H (hp hu) hv
    have hd := (h.diff.rate (k := k) ((tendsto_id.prodMk ht).mono_left hp) hv).jets le_rfl
    have he : Implicit.Jets p v 0 (graph H.root) (graph H.root) k (fderiv ℝ K) (fderiv ℝ K) := by
      exact same_jets hd
    exact JetRate.of_jets (Implicit.Jets.implicit hv hs hs (Compared.same hb) he)
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.CoreRoot
section -- module Hilbert16.Insertion.CoreCoord
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Core
open Flags Elimination
variable {V P E F : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l : Filter V} {f : V → E}
theorem const (x : E) : Core l (fun _ => x) :=
  of_rates (Eventually.of_forall fun _ => analyticAt_const) (fun _ _ _ hu _ => JetRate.const hu x)
theorem clm (L : V →L[ℝ] E) {x : E} (ht : Tendsto L l (𝓝 x)) : Core l L :=
  of_rates (Eventually.of_forall fun _ => L.analyticAt _) (fun _ hp _ hu _ =>
    JetRate.clm hu L (Implicit.Rate.bounded hu ((ht.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))))
theorem pre [CompleteSpace E] [CompleteSpace F] (L : V →L[ℝ] E) {p : Filter E} {g : E → F}
    (hg : Core p g) (ht : Tendsto L l p) : Core l (g ∘ L) := by
  simpa only [add_zero] using hg.along L (const (l := l) 0) (by simpa only [add_zero] using ht)
variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [CompleteSpace F]
  {p : Filter P} {K : P × E → E} {x : E}
theorem coordinate (C : Coordinate p K x) (hk : Core (p ×ˢ 𝓝 x) K) :
    Core (p ×ˢ 𝓝 0) C.box.root := by
  let r := (p ×ˢ 𝓝 (0:E)) ×ˢ 𝓝 x
  let π := ContinuousLinearMap.fst ℝ (P × E) E
  let a := ((ContinuousLinearMap.fst ℝ P E).comp π).prod (ContinuousLinearMap.snd ℝ (P × E) E)
  let b := (ContinuousLinearMap.snd ℝ P E).comp π
  have ha : Tendsto a r (p ×ˢ 𝓝 x) := (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have hb : Tendsto b r (𝓝 0) := tendsto_snd.comp tendsto_fst
  have h : Core r (Elimination.target K) := by
    have hh := (hk.pre a ha).add ((clm b hb).map (-ContinuousLinearMap.id ℝ E))
    change Core r (fun z => K (z.1.1,z.2) + - z.1.2) at hh
    simp only [← sub_eq_add_neg] at hh
    exact hh
  exact root C.box C.large C.limit h
theorem restore {g : P × E → F} (C : Coordinate p K x) (hk : Core (p ×ˢ 𝓝 x) K)
    (hg : Core (p ×ˢ 𝓝 x) g) : Core (p ×ˢ 𝓝 0) (g ∘ C.restore) := by
  let L := (ContinuousLinearMap.inl ℝ P E).comp (ContinuousLinearMap.fst ℝ P E)
  let J := ContinuousLinearMap.inr ℝ P E
  have he : (fun z => L z + J (C.box.root z)) = C.restore := by
    funext z; simp [L,J,Coordinate.restore]
  rw [← he]
  apply hg.along L ((coordinate C hk).map J)
  change Tendsto (fun z => L z + J (C.box.root z)) _ _
  rw [he]; exact tendsto_fst.prodMk C.limit
variable {B : Box} {A : B.Axis} {g : B.X × B.Y → F}
theorem put (h : Core B.ranges g) : Core (A.rest.ranges ×ˢ 𝓝 A.t) (g ∘ A.put) := by
  have he : (fun z => A.turn z + (0,A.origin)) = A.put := by
    funext z; exact Prod.ext (add_zero _) (add_comm _ _)
  rw [← he]
  exact h.along A.turn (const _) (by rw [he]; exact A.put_limit)
theorem realize {f : B.Scalar} {m : ℕ} (C : A.Contacts f m)
    (hk : Core B.ranges (pivot C)) (hg : Core B.ranges g) :
    Core (A.rest.ranges ×ˢ 𝓝 0) (g ∘ Insertion.realize C) := by
  have ht := hk.put (A := A)
  rw [pivot,A.jets] at ht
  exact restore C.chart ht hg.put
end Hilbert16.Insertion.Core
end
end -- module Hilbert16.Insertion.CoreCoord
section -- module Hilbert16.Insertion.RestoreCore
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Reexpansion Flags TrialSegment
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} {l : Filter ι} {p : Filter P} {x : ι → P × ℝ}
  (L : Floor l) {f : P × ℝ → E}
public def reverse (f : P × ℝ → E) : Reexpansion.Segment (P × ℝ) (P × ℝ) E :=
  ⟨id,fun z => -z.2,(0,1),f⟩
namespace reverse
variable (f)
theorem eq (z : P × ℝ) : (reverse f).goal z = f (z.1,0) := by
  rw [Segment.target]
  change f (z + -z.2 • (0,1)) = _
  congr 1
  ext <;> simp
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem goes (hx : Tendsto x l (p ×ˢ 𝓝 0)) :
    Tendsto ((reverse f).path ∘ sample x) (zone l) (p ×ˢ 𝓝 0) := by
  have hz : Tendsto (fun i : ι × ℝ => (x i.1).2) (zone l) (𝓝 0) :=
    (tendsto_snd.comp hx).comp tendsto_fst
  have hd : Tendsto (fun i : ι × ℝ => (x i.1).2 * (1-i.2)) (zone l) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hz.norm)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with i hi
    rw [norm_mul,Real.norm_eq_abs (1-i.2),abs_of_nonneg (sub_nonneg.mpr hi.2)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ hi.1)
  refine (((tendsto_fst.comp hx).comp tendsto_fst).prodMk hd).congr' (Eventually.of_forall fun i => ?_)
  apply Prod.ext
  · simp [Segment.path,reverse,TrialSegment.sample]
  simp [Segment.path,reverse,TrialSegment.sample]; ring
end reverse
variable [CompleteSpace P] [CompleteSpace E]
theorem Core.reverse_estimate (hf : Core (p ×ˢ 𝓝 0) f)
    (hx : Tendsto x l (p ×ˢ 𝓝 0)) {M : ℝ} (hh : ∀ᶠ i in l, |(x i).2| ≤ M * L.r i)
    (k n : ℕ) :
    JetRate l (clock L) x 0 k ((n:ℝ)-k) ((reverse f).goal - (reverse f).approximation n) := by
  let S := reverse f
  let X := P × ℝ
  let A := ContinuousLinearMap.snd ℝ ℝ X
  let W := -(ContinuousLinearMap.snd ℝ P ℝ).comp A
  let T := ContinuousLinearMap.fst ℝ ℝ X
  have hu : Tendsto (clock L ∘ Prod.fst) (zone l) atTop := (time L).comp tendsto_fst
  have hw : Implicit.Rate (zone l) (clock L ∘ Prod.fst) 1 (W ∘ sample x) := by
    have hb : Implicit.Rate (zone l) (clock L ∘ Prod.fst) 1 (L.r ∘ Prod.fst) := by
      intro d hd
      filter_upwards [tendsto_fst.eventually L.pos,tendsto_fst.eventually (weight L 1),
        hu.eventually_ge_atTop 0] with i hi he ht
      simp only [Nat.cast_one,pow_one] at he
      rw [comp_apply,Real.norm_of_nonneg hi.le,← he]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd.le) ht)
    have ht := (Implicit.Rate.const hu M).product hb (v := W ∘ sample x) (by
      filter_upwards [tendsto_fst.eventually hh,tendsto_fst.eventually L.pos] with i hi ht
      change ‖-(x i.1).2‖ ≤ ‖M‖ * ‖L.r i.1‖
      rw [norm_neg,Real.norm_of_nonneg ht.le]
      exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le))
    rwa [zero_add] at ht
  have hp (j) : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 0 j 0 W :=
    JetRate.clm hu W (hw.weaken zero_le_one)
  have ht : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 0 (k+1) 0 T := by
    apply JetRate.clm hu
    apply Implicit.Rate.bounded hu (B := 1)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with i hi
    change |i.2| ≤ 1
    rw [abs_of_nonneg hi.1]; exact hi.2
  let e := fun z : ℝ × X => z.1 • (-z.2.2 • S.direction)
  have hE : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 0 (k+1) 0 e := by
    have he := (hp (k+1)).bilin (JetRate.const hu S.direction) hu (ContinuousLinearMap.lsmul ℝ ℝ)
    have hd := ht.bilin he hu (ContinuousLinearMap.lsmul ℝ ℝ)
    simp only [zero_add] at hd
    exact hd
  have ha := reverse.goes f hx
  have hg : Bounds l (clock L) x k 0 (S.derivative n ∘ S.path) :=
    rate_translate A hu hE (Core.tower (S := S) hf ha hu n)
  have hv : ∀ᶠ i in zone l, S.Valid (sample x i) :=
    (ha.eventually hf.analytic).mono fun _ hi => ⟨analyticAt_id,analyticAt_snd.neg,hi⟩
  have hr : JetRate (zone l) (clock L ∘ Prod.fst) (sample x) 1 k 1 (constantAlong S.pivot) :=
    charge (hp k) hw zero_le_one (by norm_num)
  simpa only [mul_one,add_zero] using Segment.estimate hv (time L) hr zero_le_one hg
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RestoreCore
section -- module Hilbert16.Insertion.PivotDiff
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Scales
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
public def jacobian := diff (pivot C) (0,A.dir)
public def iterate (f : B.Scalar) : ℕ → B.Scalar
  | 0 => f
  | n+1 => diff (iterate f n) (0,A.dir) / jacobian C
theorem pivot_eq {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U) :
    pivot C (realize C q) = q.2 :=
  (congrFun (A.jets _) _).trans (C.chart.apply_restore hq)
theorem realize_analytic {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U) : AnalyticAt ℝ (realize C) q :=
  (A.analytic _).comp (C.chart.analytic q hq)
theorem derivative_realize {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U) :
    fderiv ℝ (realize C) q (0,1) = fderiv ℝ C.chart.box.root q (0,1) • (0,A.dir) := by
  have he := (A.has_put _).comp q (hasFDerivAt_fst.prodMk (C.chart.box.analytic_root q hq).differentiableAt.hasFDerivAt)
  change HasFDerivAt (realize C) _ q at he
  rw [he.fderiv]
  let a := fderiv ℝ C.chart.box.root q (0,1)
  change (0,A.e (0,a)) = a • (0,A.e (0,1))
  apply Prod.ext
  · simp
  change A.e (0,a) = a • A.e (0,1)
  rw [← map_smul]
  simp
theorem derivative_pull {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U)
    {f : B.Scalar} (hf : DifferentiableAt ℝ f (realize C q)) :
    diff (f ∘ realize C) (0,1) q = fderiv ℝ C.chart.box.root q (0,1) * diff f (0,A.dir) (realize C q) := by
  unfold diff
  rw [fderiv_comp q hf (realize_analytic C hq).differentiableAt,ContinuousLinearMap.comp_apply,
    derivative_realize C hq,map_smul]
  rfl
theorem jacobian_inverse {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U)
    (hk : DifferentiableAt ℝ (pivot C) (realize C q)) :
    fderiv ℝ C.chart.box.root q (0,1) * jacobian C (realize C q) = 1 := by
  have ht : (pivot C ∘ realize C) =ᶠ[𝓝 q] Prod.snd :=
    (C.chart.box.openSet.eventually_mem hq).mono fun _ h => pivot_eq C h
  rw [jacobian,← derivative_pull C hq hk,diff,ht.fderiv_eq,hasFDerivAt_snd.fderiv]
  rfl
theorem analytic_iterate {z} (hk : AnalyticAt ℝ (pivot C) z) (hn : jacobian C z ≠ 0)
    {f : B.Scalar} (hf : AnalyticAt ℝ f z) (n : ℕ) : AnalyticAt ℝ (iterate C f n) z := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (analytic_diff ih _).div (analytic_diff hk _) hn
theorem derivative_tower {f : B.Scalar} (n : ℕ) {q : (B.X × A.E) × ℝ} (hq : q ∈ C.chart.U)
    (hk : AnalyticAt ℝ (pivot C) (realize C q)) (hf : AnalyticAt ℝ f (realize C q)) :
    (reverse (f ∘ realize C)).derivative n q = iterate C f n (realize C q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have he : (reverse (f ∘ realize C)).derivative n =ᶠ[𝓝 q] iterate C f n ∘ realize C := by
      filter_upwards [C.chart.box.openSet.eventually_mem hq,
        (realize_analytic C hq).continuousAt.eventually (hk.eventually_analyticAt.and hf.eventually_analyticAt)]
        with z hz ha
      exact ih hz ha.1 ha.2
    have hj := jacobian_inverse C hq hk.differentiableAt
    have hn : jacobian C (realize C q) ≠ 0 := by intro h; rw [h,mul_zero] at hj; exact zero_ne_one hj
    have ha := (analytic_iterate C hk hn hf n).differentiableAt
    change diff ((reverse (f ∘ realize C)).derivative n) (0,1) q = _
    unfold diff
    rw [he.fderiv_eq]
    change diff (iterate C f n ∘ realize C) (0,1) q = diff (iterate C f n) (0,A.dir) (realize C q) / _
    rw [derivative_pull C hq ha,eq_div_iff hn,mul_right_comm,hj,one_mul]
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.PivotDiff
section -- module Hilbert16.Insertion.Rebuild
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
public def changePivot (z : B.X × B.Y) := ((A.unpack z).1,pivot C z)
public def freeze (z : B.X × B.Y) := StateGraph.embed C (A.unpack z).1
public def rebuild (f : B.Scalar) (N : ℕ) (z : B.X × B.Y) :=
  ∑ j ∈ Finset.range N, ((-pivot C z)^j / j.factorial) * iterate C f j z
theorem change_goes : Tendsto (changePivot C) B.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
  (tendsto_fst.comp A.unpack_limit).prodMk (A.root_contact C).base
theorem change_formula (h : Core B.ranges (pivot C)) :
    ∃ (L : B.X × B.Y →L[ℝ] (B.X × A.E) × ℝ) (g : B.X × B.Y → (B.X × A.E) × ℝ),
      Core B.ranges g ∧ changePivot C = fun z => L z + g z := by
  let J := (ContinuousLinearMap.fst ℝ A.E ℝ).comp A.e.symm.toContinuousLinearMap
  let H := (ContinuousLinearMap.fst ℝ B.X B.Y).prod (J.comp (ContinuousLinearMap.snd ℝ B.X B.Y))
  refine ⟨H.prod 0,_,(Core.const (0,-J A.origin)).pair h,?_⟩
  funext z
  change ((z.1,J (z.2 - A.origin)),pivot C z) = ((z.1 + 0,J z.2 + -J A.origin),0 + pivot C z)
  rw [map_sub,sub_eq_add_neg,add_zero,zero_add]
theorem change_recover (h : Core B.ranges (pivot C)) :
    ∀ᶠ z in B.nearby, changePivot C z ∈ C.chart.U ∧ realize C (changePivot C z) = z := by
  have ha : ∀ᶠ z in B.ranges, ContinuousAt (changePivot C) z := by
    obtain ⟨L,g,hg,he⟩ := change_formula C h
    rw [he]
    exact hg.analytic.mono fun _ h => L.continuous.continuousAt.add h.continuousAt
  have he : Continuous (fun z : B.X × B.Y => (A.unpack z).2) := by
    change Continuous (fun z : B.X × B.Y => (A.e.symm (z.2-A.origin)).2)
    exact continuous_snd.comp (A.e.symm.continuous.comp (continuous_snd.sub continuous_const))
  apply eventually_bind.mpr
  filter_upwards [ha,(change_goes C).eventually C.chart.large,
    (tendsto_snd.comp A.unpack_limit).eventually (Metric.ball_mem_nhds _ C.chart.pos)] with z hz ht hv
  filter_upwards [hz.eventually (C.chart.box.openSet.eventually_mem ht),
    he.continuousAt.eventually (Metric.isOpen_ball.eventually_mem hv)] with w hw hu
  refine ⟨hw,?_⟩
  have hf : vertical (A.field F) (m-1) (A.unpack w) = pivot C w := by
    rw [← A.jets,comp_apply,A.put_unpack]
  exact (congrArg A.put (C.chart.recover hw (Metric.ball_subset_closedBall hu) hf)).trans (A.put_unpack _)
theorem rebuild_near (h : Core B.ranges (pivot C)) {f : B.Scalar} (hf : Core B.ranges f) (N : ℕ) :
    (reverse (f ∘ realize C)).approximation N ∘ changePivot C =ᶠ[B.nearby] rebuild C f N := by
  have hk := eventually_bind.mpr (h.analytic.mono fun _ hz => hz.eventually_analyticAt)
  have hv := eventually_bind.mpr (hf.analytic.mono fun _ hz => hz.eventually_analyticAt)
  filter_upwards [change_recover C h,hk,hv] with z hz hk hv
  rw [comp_apply,Reexpansion.Segment.coefficients]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * (reverse (f ∘ realize C)).derivative j (changePivot C z) = _
  rw [derivative_tower C j hz.1 (by rwa [hz.2]) (by rwa [hz.2]),hz.2]
  rfl
theorem freeze_eq (f : B.Scalar) :
    (reverse (f ∘ realize C)).goal ∘ changePivot C = f ∘ freeze C := by
  funext z; rw [comp_apply,reverse.eq]; rfl
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Rebuild
section -- module Hilbert16.Insertion.RebuildError
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
open Reexpansion
theorem Core.freeze {f : B.Scalar} (h : Core B.ranges (pivot C)) (hf : Core B.ranges f) :
    Core B.ranges (f ∘ Insertion.freeze C) := by
  have he := Core.realize C h hf
  let X := (B.X × A.E) × ℝ
  let P : X →L[ℝ] X := (ContinuousLinearMap.fst ℝ _ _).prod 0
  let t := A.rest.ranges ×ˢ 𝓝 (0:ℝ)
  have hp : Tendsto P t t := tendsto_fst.prodMk tendsto_const_nhds
  obtain ⟨L,g,hg,hL⟩ := change_formula C h
  have ht := (he.pre P hp).along L hg (hL ▸ change_goes C)
  rw [← hL] at ht
  exact ht
variable {ι : Type} {l : Filter ι} (D : Floor l) {f : B.Scalar} (hk : Core B.ranges (pivot C))
  (hf : Core B.ranges f)
include hk hf
theorem rebuild_error {x : ι → B.X × B.Y} (hx : Tendsto x l B.ranges)
    {M : ℝ} (hw : ∀ᶠ i in l, |pivot C (x i)| ≤ M * D.r i) (n k : ℕ) :
    JetRate l (clock D) x 0 k ((n:ℝ)-k) (f ∘ freeze C - rebuild C f n) := by
  let S := reverse (f ∘ realize C)
  have ht := (Core.realize C hk hf).reverse_estimate D ((change_goes C).comp hx) hw k n
  obtain ⟨L,g,hg,hL⟩ := change_formula C hk
  rw [hL] at ht
  have he := rate_translate L (time D) (hg.rate hx (time D)) ht
  rw [← hL] at he
  refine he.congr ?_
  filter_upwards [hx.eventually (eventually_bind.mp (rebuild_near C hk hf n))] with i hi
  filter_upwards [hi] with z hz
  exact congrArg₂ (· - ·) (congrFun (freeze_eq C f) z) hz
theorem rebuild_jets {x : ℕ → ι → B.X × B.Y}
    (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.ranges)
    (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * D.r i) (k : ℕ) :
    Reexpansion.Jets (lifts D) (points x) (points x) k (fun _ => f ∘ freeze C) (family (rebuild C f)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)-k) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := -(k:ℝ)))
  refine compare D (f := fun _ => f ∘ freeze C) (a := 0) ht ?_ ?_
  · exact hx.mono fun _ h => (Core.freeze C hk hf).rate h (time D)
  filter_upwards [hx,hw] with n hn hd
  obtain ⟨M,hM⟩ := hd
  exact rebuild_error C D hk hf hn hM n k
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RebuildError
section -- module Hilbert16.Insertion.SignedRebuild
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {K : GraphRules} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  (h : K.Signed B F)
include h
theorem Signed.from_mem {f : B.Scalar} (hf : f ∈ K.algebra B) : K.Signed B f := by
  cases h with
  | intro G hg _ => exact .intro G hg hf
theorem Signed.pivot : K.Signed B (Insertion.pivot C) := by
  cases h with
  | intro G hg hF => exact .intro G hg (K.jet G hg hF (m-1) _)
theorem Signed.jacobian : B.box.Stable (Insertion.jacobian C) := by
  have ht := (A.root_contact C).derivative_limit (Signed.pivot C h).differentiated.analytic
  obtain ⟨c,hc,ht⟩ := ht
  exact stable_of_limit (ht.mono_left B.box.ranges_le_nearby) hc
theorem Signed.constant (v : ℝ) : (fun _ => v) ∈ K.algebra B := by
  cases h with
  | intro G hg _ => exact K.ordinary G hg (g := fun _ => v) analyticAt_const
variable (D : K.Differential) {f : B.Scalar} (hf : K.Signed B f)
include D hf
theorem Differential.iterate (j : ℕ) : K.Signed B (Insertion.iterate C f j) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    have ht := D.inv (D.partials (Signed.pivot C h) (0,A.dir)) (Signed.jacobian C h)
    refine h.from_mem ?_
    rw [Insertion.iterate,div_eq_mul_inv]
    exact (K.algebra _).mul_mem (D.partials ih _).mem ht.mem
theorem Differential.rebuild (n : ℕ) : K.Signed B (Insertion.rebuild C f n) := by
  have he : Insertion.rebuild C f n =
      ∑ j ∈ Finset.range n, (-pivot C)^j * (fun _ => (j.factorial:ℝ)⁻¹) * Insertion.iterate C f j := by
    funext z; simp only [Insertion.rebuild,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,div_eq_mul_inv]
  rw [he]
  let R := K.algebra B
  exact h.from_mem (R.sum_mem fun j _ => R.mul_mem (R.mul_mem
    (R.pow_mem (R.neg_mem (Signed.pivot C h).mem) j) (h.constant _)) (Differential.iterate C h D hf j).mem)
variable (W : K.WidthRules) (hb : B.box.BoundedValues f)
include W hb
theorem Differential.rebuild_jets {ι : Type} {l : Filter ι} (L : Floor l) {x : ℕ → ι → B.box.X × B.box.Y}
    (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.box.ranges)
    (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * L.r i) (k : ℕ) :
    Reexpansion.Jets (Reexpansion.lifts L) (Reexpansion.points x) (Reexpansion.points x) k
      (fun _ => f ∘ freeze C) (Reexpansion.family (Insertion.rebuild C f)) :=
  Insertion.rebuild_jets C L
    (D.core W (Signed.pivot C h) (bounded_of_limit (A.root_contact C).base)) (D.core W hf hb) hx hw k
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.SignedRebuild
section -- module Hilbert16.Insertion.AlgebraLeaf
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)
public structure Leaf (K : GraphRules) (B : Chart) (f : B.Scalar) : Prop where
  signed : K.Signed B f
  bounded : B.box.BoundedValues f
namespace Leaf
variable {f g : B.Scalar} (h : K.Leaf B f)
include h in
theorem limit : ∃ a, Tendsto f B.box.ranges (𝓝 a) := by
  obtain ⟨_,_,he⟩ := h.signed.differentiated.bounded h.bounded
  exact ⟨_,he.values⟩
include D W h in
theorem core : Core B.box.ranges f := D.core W h.signed h.bounded
theorem const (hf : K.Signed B f) (v : ℝ) : K.Leaf B (fun _ => v) :=
  ⟨hf.from_mem (hf.constant v),bounded_of_limit tendsto_const_nhds⟩
include h in
theorem add (t : K.Leaf B g) : K.Leaf B (f+g) := by
  obtain ⟨_,hf⟩ := h.limit
  obtain ⟨_,hg⟩ := t.limit
  exact ⟨h.signed.from_mem ((K.algebra B).add_mem h.signed.mem t.signed.mem),bounded_of_limit (hf.add hg)⟩
include h in
theorem neg : K.Leaf B (-f) := by
  obtain ⟨_,hf⟩ := h.limit
  exact ⟨h.signed.from_mem ((K.algebra B).neg_mem h.signed.mem),bounded_of_limit hf.neg⟩
include h in
theorem mul (t : K.Leaf B g) : K.Leaf B (f*g) := by
  obtain ⟨_,hf⟩ := h.limit
  obtain ⟨_,hg⟩ := t.limit
  exact ⟨h.signed.from_mem ((K.algebra B).mul_mem h.signed.mem t.signed.mem),bounded_of_limit (hf.mul hg)⟩
include h in
theorem pow (n : ℕ) : K.Leaf B (f^n) := by
  obtain ⟨_,hf⟩ := h.limit
  exact ⟨h.signed.from_mem ((K.algebra B).pow_mem h.signed.mem n),bounded_of_limit (hf.pow n)⟩
include D h in
theorem inv (hs : B.box.Stable f) : K.Leaf B f⁻¹ := by
  obtain ⟨c,hc,ht⟩ := hs
  exact ⟨D.inv h.signed ⟨c,hc,ht⟩,bounded_slice ((ht.inv₀ hc).abs.eventually (eventually_le_nhds (lt_add_one _)))⟩
include D W h in
theorem diff (v : B.box.X × B.box.Y) : K.Leaf B (Scales.diff f v) :=
  ⟨D.partials h.signed v,partial_bounded (W.slope h.signed h.bounded) v⟩
theorem weight (hf : K.Signed B f) {a : Exponent B.n} (ha : 0 ≤ a) : K.Leaf B (B.W.monomial a) := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he,B.W.one]; exact const hf 1
  exact ⟨hf.weight a,bounded_of_limit (B.W.small ha _)⟩
theorem sum {I : Type} (hf : K.Signed B f) {u : I → B.Scalar} (s : Finset I)
    (ht : ∀ i ∈ s, K.Leaf B (u i)) : K.Leaf B (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact const hf 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ht _ (Finset.mem_insert_self ..)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
theorem pivot (hF : K.Signed B F) : K.Leaf B (Insertion.pivot C) :=
  ⟨Signed.pivot C hF,bounded_of_limit (A.root_contact C).base⟩
include D W h in
theorem iterate (hF : K.Signed B F) (j : ℕ) : K.Leaf B (Insertion.iterate C f j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Insertion.iterate,div_eq_mul_inv]
    exact (ih.diff D W _).mul (((pivot C hF).diff D W _).inv D (Signed.jacobian C hF))
end Leaf
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.AlgebraLeaf
section -- module Hilbert16.Insertion.TangentLeaf
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)
open Scales
variable (h : K.Signed B F) {f : B.Scalar}
public def preMass (_C : A.Contacts F m) : B.Scalar :=
  ∑ j ∈ Finset.range (m-1), (Scales.jet F j A.dir)^power m j
theorem preMass_eq : preMass C ∘ StateGraph.embed C = C.H := by
  funext z
  simp only [preMass,Contact.H,Elimination.mass,comp_apply,Finset.sum_apply,Pi.pow_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (· ^ power m i) (congrFun (A.jets i) (z,C.base z))
include h in
theorem preMass_leaf : K.Leaf B (preMass C) := by
  apply Leaf.sum h (Finset.range (m-1))
  intro j hj
  have hm : j < m := by have := Finset.mem_range.mp hj; omega
  have hs : K.Signed B (Scales.jet F j A.dir) := by
    cases h with
    | intro G hg hf => exact .intro G hg (K.jet G hg hf _ _)
  exact (Leaf.mk hs (bounded_of_limit (A.jets_limit (C.low j hm)))).pow _
public def tangent (v : A.rest.X × A.rest.Y) (f : B.Scalar) :=
  Scales.diff f (A.flat v) - Scales.diff (Insertion.pivot C) (A.flat v) * Insertion.iterate C f 1
include D W h in
theorem tangent_leaf (v : A.rest.X × A.rest.Y) (hf : K.Leaf B f) : K.Leaf B (tangent C v f) := by
  rw [tangent,sub_eq_add_neg]
  exact (hf.diff D W _).add ((((Leaf.pivot C h).diff D W _).mul (Leaf.iterate C D W hf h 1)).neg)
include h in
theorem tangent_eq (v : A.rest.X × A.rest.Y) (hf : K.Signed B f) :
    diff (f ∘ StateGraph.embed C) v =ᶠ[A.rest.nearby] tangent C v f ∘ StateGraph.embed C := by
  have ht := A.root_contact C
  have ha := (Signed.pivot C h).differentiated.analytic
  have hb := eventually_bind.mpr (hf.differentiated.analytic.mono fun _ h => h.eventually_analyticAt)
  filter_upwards [ht.derivative ha v,ht.near_analytic,ht.nearby.eventually hb] with z he hx hz
  have hv := Axis.diff_plan hx.differentiableAt hz.differentiableAt v
  rw [he] at hv
  change diff (f ∘ A.plan C.base) v z =
    diff f (A.flat v) (A.plan C.base z) - diff (pivot C) (A.flat v) (A.plan C.base z) *
      (diff f (0,A.dir) (A.plan C.base z) / diff (pivot C) (0,A.dir) (A.plan C.base z))
  rw [hv]; dsimp only [pivot,comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply]; ring
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.TangentLeaf
section -- module Hilbert16.Insertion.Fractions
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} {B : Chart}
public structure Fraction (K : GraphRules) (B : Chart) where
  num : B.Scalar
  leaf : K.Leaf B num
  order : Exponent B.n
  nonneg : 0 ≤ order
namespace Fraction
variable (f g : K.Fraction B)
public abbrev den := B.W.monomial f.order
public def read := f.num / f.den
theorem denom : K.Leaf B f.den := Leaf.weight f.leaf.signed f.nonneg
theorem signed : K.Signed B f.read := f.leaf.signed.normalize f.order
public def mkLeaf {a : B.Scalar} (h : K.Leaf B a) : K.Fraction B := ⟨a,h,0,le_rfl⟩
theorem mkLeaf_eq {a : B.Scalar} (h : K.Leaf B a) : (mkLeaf h).read = a := by
  simp only [read,den,mkLeaf,B.W.one,div_one]
public def add : K.Fraction B :=
  ⟨_,(f.leaf.mul g.denom).add (g.leaf.mul f.denom),f.order+g.order,add_nonneg f.nonneg g.nonneg⟩
public def mul : K.Fraction B :=
  ⟨_,f.leaf.mul g.leaf,f.order+g.order,add_nonneg f.nonneg g.nonneg⟩
public def divide (a : Exponent B.n) (h : 0 ≤ a) : K.Fraction B :=
  ⟨_,f.leaf,f.order+a,add_nonneg f.nonneg h⟩
theorem add_eq : (f.add g).read = f.read + g.read := by
  funext z
  simp only [read,den,add,B.W.add,Pi.div_apply,Pi.mul_apply,Pi.add_apply]
  field_simp [(B.W.pos f.order z).ne',(B.W.pos g.order z).ne']
theorem mul_eq : (f.mul g).read = f.read * g.read := by
  funext z
  simp only [read,den,mul,B.W.add,Pi.div_apply,Pi.mul_apply,div_mul_div_comm]
theorem divide_eq (a : Exponent B.n) (h : 0 ≤ a) : (f.divide a h).read = B.W.normalize a f.read := by
  funext z
  simp only [read,den,divide,B.W.add,Scales.normalize,Pi.div_apply,Pi.mul_apply,div_div]
variable {ι : Type} {l : Filter ι} (L : Floor l) (z : ι → B.box.X × B.box.Y)
public def Visible := L.Visible (f.den ∘ z)
theorem Visible.of_add {a b : Exponent B.n} (h : L.Visible (B.W.monomial a ∘ z))
    (k : L.Visible (B.W.monomial b ∘ z)) : L.Visible (B.W.monomial (a+b) ∘ z) := by
  rw [B.W.add]
  exact h.mul k
variable {L z f g}
theorem Visible.leaf {a : B.Scalar} (h : K.Leaf B a) : (mkLeaf h).Visible L z := by
  rw [Visible,den,mkLeaf,B.W.one]
  exact Floor.visible_of_limit tendsto_const_nhds one_ne_zero
theorem Visible.add (h : f.Visible L z) (k : g.Visible L z) : (f.add g).Visible L z :=
  Visible.of_add L z h k
theorem Visible.mul (h : f.Visible L z) (k : g.Visible L z) : (f.mul g).Visible L z :=
  Visible.of_add L z h k
theorem Visible.divide (h : f.Visible L z) {a : Exponent B.n} (ha : 0 ≤ a)
    (hv : L.Visible (B.W.monomial a ∘ z)) : (f.divide a ha).Visible L z :=
  Visible.of_add L z h hv
end Fraction
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.Fractions
section -- module Hilbert16.Insertion.FractionDiff
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)
open Scales
variable (h : K.Signed B F) (v : A.rest.X × A.rest.Y) (f : K.Fraction B)
public def Fraction.deriv : K.Fraction B :=
  ⟨_,((tangent_leaf C D W h v f.leaf).mul f.denom).add
      ((f.leaf.mul (tangent_leaf C D W h v f.denom)).neg),f.order + f.order,add_nonneg f.nonneg f.nonneg⟩
theorem Signed.embed_analytic {g : B.Scalar} (hg : K.Signed B g) :
    ∀ᶠ z in A.rest.nearby, AnalyticAt ℝ (g ∘ StateGraph.embed C) z := by
  have hr := A.root_contact C
  apply eventually_bind.mpr
  filter_upwards [hr.plan_analytic,hr.plan_goes.eventually hg.differentiated.analytic] with z ha hb
  exact (hb.comp ha).eventually_analyticAt
theorem Fraction.deriv_eq :
    diff (f.read ∘ StateGraph.embed C) v =ᶠ[A.rest.nearby] (Fraction.deriv C D W h v f).read ∘ StateGraph.embed C := by
  let e := StateGraph.embed C
  have he : (f.read ∘ e) * (f.den ∘ e) = f.num ∘ e := by
    funext u; exact div_mul_cancel₀ _ (B.W.pos _ _).ne'
  filter_upwards [tangent_eq C h v f.leaf.signed,tangent_eq C h v f.denom.signed,
    Signed.embed_analytic C f.signed,Signed.embed_analytic C f.denom.signed] with z h₁ h₂ ha hb
  have ht := congrArg (fun g => diff g v z) he
  rw [diff,fderiv_mul ha.differentiableAt hb.differentiableAt,add_apply,smul_apply,smul_apply] at ht
  change f.read (e z) * diff (f.den ∘ e) v z + f.den (e z) * diff (f.read ∘ e) v z = diff (f.num ∘ e) v z at ht
  rw [h₁,h₂] at ht
  change _ = (tangent C v f.num (e z) * f.den (e z) + -(f.num (e z) * tangent C v f.den (e z))) /
    B.W.monomial (f.order+f.order) (e z)
  rw [B.W.add,Pi.mul_apply]
  have hn : f.den (e z) ≠ 0 := (B.W.pos _ _).ne'
  change f.num (e z) / f.den (e z) * tangent C v f.den (e z) +
    f.den (e z) * diff (f.read ∘ e) v z = tangent C v f.num (e z) at ht
  rw [eq_div_iff (mul_ne_zero hn hn)]
  field_simp at ht
  linear_combination ht
theorem Fraction.Visible.deriv {ι : Type} {l : Filter ι} {L : Floor l} {z}
    (hv : f.Visible L z) : (Fraction.deriv C D W h v f).Visible L z :=
  Fraction.Visible.of_add L z hv hv
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.FractionDiff
section -- module Hilbert16.Insertion.VisibleRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {ι : Type} {l : Filter ι} {L : Floor l} {w : ι → ℝ} {M : ℝ}
theorem visible_root {B : Box} {n : ℕ} (W : Scales B n) (a : Exponent n) {p : ι → B.X × B.Y}
    (hh : ∀ᶠ i in l, |w i| ≤ M * L.r i) (h : L.Visible (W.monomial a ∘ p)) :
    ∃ k : ℕ, 0 < k ∧ Tendsto (fun i => w i / W.monomial (Scales.fraction a k) (p i)) l (𝓝 0) := by
  obtain ⟨k,c,hc,hv⟩ := h
  refine ⟨k+1,by omega,(power_zero (by omega : 0 < k+1)).mp ?_⟩
  have ht : Tendsto (fun i => M^(k+1)/c * L.r i) l (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul _
  apply squeeze_zero_norm' _ ht
  filter_upwards [hh,hv,L.pos] with i hi hv hr
  change c * L.r i^k ≤ ‖W.monomial a (p i)‖ at hv
  rw [Real.norm_of_nonneg (W.pos _ _).le] at hv
  rw [div_pow,fraction_power _ _ (by omega : 0 < k+1),norm_div,norm_pow,Real.norm_eq_abs,
    Real.norm_of_nonneg (W.pos _ _).le]
  calc
    _ ≤ |w i|^(k+1) / (c * L.r i^k) := div_le_div_of_nonneg_left (by positivity) (by positivity) hv
    _ ≤ (M*L.r i)^(k+1) / (c * L.r i^k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi _) (by positivity)
    _ = _ := by rw [mul_pow,pow_succ (L.r i)]; field_simp
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {p : ι → B.X × A.E}
theorem divisor_ratio (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
    (hp : Tendsto p l A.rest.ranges) (hw : Tendsto w l (𝓝 0))
    (hh : ∀ᶠ i in l, |w i| ≤ M * L.r i)
    (hv : L.Visible (baseWidth C G a ∘ p) ∨ L.Visible (fun i => movedWidth C G a (p i,w i))) :
    Tendsto (fun i => movedWidth C G a (p i,w i) / baseWidth C G a (p i)) l (𝓝 1) := by
  have ht : ∃ k : ℕ, 0 < k ∧ Tendsto (fun i => movedWidth C G (Scales.fraction a k) (p i,w i) /
      baseWidth C G (Scales.fraction a k) (p i)) l (𝓝 1) := by
    rcases hv with hv|hv
    · obtain ⟨k,hk,he⟩ := visible_root G.W a (p := StateGraph.embed C ∘ p) hh hv
      exact ⟨k,hk,relative_base C hg hf (Scales.fraction_pos ha hk) hp hw he⟩
    obtain ⟨k,hk,he⟩ := visible_root G.W a (p := fun i => realize C (p i,w i)) hh hv
    exact ⟨k,hk,relative_moved C hg hf (Scales.fraction_pos ha hk) hp hw he⟩
  obtain ⟨k,hk,he⟩ := ht
  simpa only [one_pow,div_pow,movedWidth,baseWidth,comp_apply,fraction_power _ _ hk] using he.pow k
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.VisibleRoot
section -- module Hilbert16.Insertion.RebuiltDivisor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
open Reexpansion
variable {ι : Type} {l : Filter ι} (L : Floor l) (hc : Core B.ranges (pivot C))
  {x : ℕ → ι → B.X × B.Y} (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.ranges)
  (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * L.r i)
  {g : B.Scalar} (hg : Core B.ranges g)
include hc hx hw hg
theorem rebuild_inverse (hv : (lifts L).Visible (fun q => g (freeze C (points x q)))) (k : ℕ) :
    Reexpansion.Jets (lifts L) (points x) (points x) k
      (fun _ => (g ∘ freeze C)⁻¹) (family fun n => (rebuild C g n)⁻¹) := by
  have ht := rebuild_jets C L hc hg hx hw k
  have hu : ∀ᶠ q in depths l, IsUnit (g (freeze C (points x q))) :=
    hv.nonzero.mono fun _ h => isUnit_iff_ne_zero.mpr h
  have he : Ring.inverse = (Inv.inv : ℝ → ℝ) := funext Ring.inverse_eq_inv
  have h := (ht.stability hu (by rw [he]; exact hv.inverse)).2
  rw [he] at h
  exact h
theorem rebuild_unit (hv : (lifts L).Visible (fun q => g (freeze C (points x q)))) :
    ∀ᶠ n in atTop, Tendsto (fun i => rebuild C g n (x n i) / g (freeze C (x n i))) l (𝓝 1) := by
  have he := (rebuild_jets C L hc hg hx hw 0).symm.value.error.div hv
  filter_upwards [fixed_zero he,(at_depth _).mp hv.nonzero] with n hn hu
  have ht := hn.add_const 1
  rw [zero_add] at ht
  refine ht.congr' (hu.mono fun i hi => ?_)
  change (rebuild C g n (x n i) - g (freeze C (x n i))) / g (freeze C (x n i)) + 1 = _
  rw [sub_div,div_self hi,sub_add_cancel]
omit hx hw hg
variable {α : Type} {D : System α} {G : StateGraph D B} (ht : G.Tame)
  {a : Exponent (D.n+1)} (ha : 0 < a)
include ht ha
theorem active_divisor {z : ι → B.X × B.Y} (hz : Tendsto z l B.ranges)
    {M : ℝ} (hh : ∀ᶠ i in l, |pivot C (z i)| ≤ M * L.r i)
    (hv : L.Visible (G.W.monomial a ∘ freeze C ∘ z) ∨ L.Visible (G.W.monomial a ∘ z)) :
    Tendsto (fun i => G.W.monomial a (freeze C (z i)) / G.W.monomial a (z i)) l (𝓝 1) := by
  let d := G.W.monomial a
  have hm := (change_goes C).comp hz
  have he : ∀ᶠ i in l, realize C (changePivot C (z i)) = z i :=
    (hz.eventually ((change_recover C hc).filter_mono B.ranges_le_nearby)).mono fun _ h => h.2
  have hr := divisor_ratio C ht hc.slope ha (tendsto_fst.comp hm) (tendsto_snd.comp hm) hh
    (hv.imp_right fun h => h.congr (he.mono fun _ h => congrArg d h.symm))
  have hu := hr.inv₀ one_ne_zero
  rw [inv_one] at hu
  refine hu.congr' (he.mono fun i hi => ?_)
  change (d (realize C (changePivot C (z i))) / d (freeze C (z i)))⁻¹ = _
  rw [inv_div,hi]
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RebuiltDivisor
section -- module Hilbert16.Insertion.RebuildDepth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
open Reexpansion
variable {ι : Type} {l : Filter ι} (L : Floor l) {x : ι → B.X × B.Y} (hx : Tendsto x l B.ranges)
  {M : ℝ} (hw : ∀ᶠ i in l, |pivot C (x i)| ≤ M * L.r i)
  (hc : Core B.ranges (pivot C))
include hx hw hc
theorem rebuild_bound {f : B.Scalar} (hf : Core B.ranges f) {k n : ℕ} (hn : k < n) :
    ∀ᶠ i in l, |f (freeze C (x i)) - rebuild C f n (x i)| ≤ L.r i ^ k := by
  have h := (rebuild_error C L hc hf hx hw n 0).value
  filter_upwards [h k (by simpa using hn),weight L k] with i hi he
  exact hi.trans_eq he
theorem rebuild_relative {f : B.Scalar} (hf : Core B.ranges f) {q n : ℕ} (hn : q+1 < n)
    {d : ι → ℝ} {c : ℝ} (hp : 0 < c) (hd : ∀ᶠ i in l, c * L.r i^q ≤ |d i|) :
    Tendsto (fun i => (f (freeze C (x i)) - rebuild C f n (x i)) / d i) l (𝓝 0) := by
  have ht : Tendsto (fun i => L.r i / c) l (𝓝 0) := by simpa only [zero_div] using L.zero.div_const c
  apply squeeze_zero_norm' _ ht
  filter_upwards [rebuild_bound C L hx hw hc hf hn,hd,L.pos] with i hi hu hv
  rw [Real.norm_eq_abs,abs_div]
  calc
    _ ≤ L.r i^(q+1) / (c * L.r i^q) := div_le_div₀ (by positivity) hi (by positivity) hu
    _ = _ := by rw [pow_succ]; field_simp
variable {α : Type} {E : System α} {G : StateGraph E B} {a : Exponent (E.n+1)}
theorem rebuild_monomial (hg : G.Tame) (ha : 0 < a) (hf : Core B.ranges (G.W.monomial a))
    {q n : ℕ} (hn : q+1 < n) {c : ℝ} (hp : 0 < c)
    (hd : ∀ᶠ i in l, c * L.r i^q ≤ G.W.monomial a (x i)) :
    Tendsto (fun i => rebuild C (G.W.monomial a) n (x i) / G.W.monomial a (x i)) l (𝓝 1) := by
  have he : ∀ᶠ i in l, c * L.r i^q ≤ |G.W.monomial a (x i)| := hd.mono fun _ hi => hi.trans (le_abs_self _)
  have ht := active_divisor C L hc hg ha hx hw (Or.inr ⟨q,c,hp,he⟩)
  have hk := rebuild_relative C L hx hw hc hf hn hp he
  simpa only [sub_zero,sub_div,sub_sub_cancel] using ht.sub hk
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.RebuildDepth
section -- module Hilbert16.Insertion.RebuildInverse
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} {B D : Chart} {A : B.box.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  (h : K.Signed B F) (T : K.Differential) (W : K.WidthRules)
include h
theorem Signed.inverse_weight (a : Exponent B.n) : K.Signed B (B.W.monomial a)⁻¹ := by
  have he := (h.from_mem (K.algebra B).one_mem).normalize a
  rwa [Scales.normalize,one_div] at he
include T W in
set_option maxHeartbeats 600000 in
theorem Differential.rebuilt_inverse {a : Exponent B.n} (ha : 0 < a) {p : D.box.X × D.box.Y → B.box.X × B.box.Y}
    (pull : ∀ {f}, K.Signed B f → K.Signed D (f ∘ p))
    (ht : Tendsto (p ∘ D.box.slice) D.box.slices B.box.ranges)
    (L : Floor D.box.slices) {M : ℝ} (hw : ∀ᶠ i in D.box.slices, |pivot C (p (D.box.slice i))| ≤ M * L.r i)
    {q n : ℕ} (hn : q+1 < n) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ i in D.box.slices, c * L.r i^q ≤ B.W.monomial a (p (D.box.slice i))) :
    K.Signed D ((Insertion.rebuild C (B.W.monomial a) n ∘ p)⁻¹) := by
  let f := B.W.monomial a
  let g := Insertion.rebuild C f n
  have hf := h.weight a
  have hz := T.core W (Signed.pivot C h) (bounded_of_limit (A.root_contact C).base)
  have hg := T.core W hf (bounded_of_limit (B.W.small ha B.box.b))
  have hs : D.box.Stable (B.W.normalize a g ∘ p) := by
    refine ⟨1,one_ne_zero,?_⟩
    cases h with
    | intro G hG _ => exact rebuild_monomial C L ht hw hz (W.tame G hG) ha hg hn hc hd
  have hr := T.inv (pull ((Differential.rebuild C h T hf n).normalize a)) hs
  have he := pull (h.inverse_weight a)
  have hh := he.from_mem ((K.algebra D).mul_mem he.mem hr.mem)
  convert! hh using 1
  symm
  funext z
  change (f (p z))⁻¹ * (g (p z) / f (p z))⁻¹ = (g (p z))⁻¹
  rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (B.W.pos _ _).ne',one_mul]
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.RebuildInverse
section -- module Hilbert16.Insertion.FractionRebuild
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (D : K.Differential) (W : K.WidthRules)
open Reexpansion
variable (h : K.Signed B F) (f : K.Fraction B)
public def Fraction.approx (n : ℕ) : B.Scalar := rebuild C f.num n / rebuild C f.den n
include h D W in
theorem Fraction.jets {ι : Type} {l : Filter ι} (L : Floor l) {x : ℕ → ι → B.box.X × B.box.Y}
    (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.box.ranges)
    (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * L.r i)
    (hv : f.Visible (lifts L) (freeze C ∘ points x)) (k : ℕ) :
    Reexpansion.Jets (lifts L) (points x) (points x) k
      (fun _ => f.read ∘ freeze C) (family (Fraction.approx C f)) := by
  have hk := (Leaf.pivot C h).core D W
  have ht := rebuild_jets C L hk (f.leaf.core D W) hx hw k
  have ha := rebuild_inverse C L hk hx hw (f.denom.core D W) hv k
  exact ht.bilin ha (ContinuousLinearMap.mul ℝ ℝ)
include h D W in
theorem Fraction.approx_signed {E : Chart} {p : E.box.X × E.box.Y → B.box.X × B.box.Y}
    (pull : ∀ {f}, K.Signed B f → K.Signed E (f ∘ p))
    (ht : Tendsto (p ∘ E.box.slice) E.box.slices B.box.ranges)
    (L : Floor E.box.slices) {M : ℝ} (hw : ∀ᶠ i in E.box.slices, |pivot C (p (E.box.slice i))| ≤ M * L.r i)
    {q n : ℕ} (hn : q+1 < n) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ i in E.box.slices, c * L.r i^q ≤ f.den (p (E.box.slice i))) :
    K.Signed E (Fraction.approx C f n ∘ p) := by
  have hf := pull (Differential.rebuild C h D f.leaf.signed n)
  have hu : K.Signed E ((Insertion.rebuild C f.den n ∘ p)⁻¹) := by
    rcases f.nonneg.eq_or_lt with hz | hp
    · have he : f.den = 1 := by rw [Fraction.den,← hz,B.W.one]
      have hr := rebuild_bound C L ht hw ((Leaf.pivot C h).core D W) (f.denom.core D W) (by omega : 1 < n)
      have hd : Tendsto (fun i => 1 - Insertion.rebuild C f.den n (p (E.box.slice i))) E.box.slices (𝓝 0) := by
        apply squeeze_zero_norm' _ L.zero
        simpa only [comp_apply,he,Pi.one_apply,pow_one,Real.norm_eq_abs] using hr
      have hm := hd.const_sub 1
      simp only [sub_zero,sub_sub_cancel] at hm
      exact D.inv (pull (Differential.rebuild C h D f.denom.signed n)) ⟨1,one_ne_zero,hm⟩
    exact Differential.rebuilt_inverse C h D W hp pull ht L hw hn hc hd
  exact hf.from_mem ((K.algebra E).mul_mem hf.mem hu.mem)
end Hilbert16.Insertion.GraphRules
end
end -- module Hilbert16.Insertion.FractionRebuild
section -- module Hilbert16.Insertion.JointFactor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {D E : Chart} {f g : D.Scalar}
public def JointFactor (D : Chart) (f : D.Scalar) :=
  ∃ (a : Exponent D.n) (c : ℝ), c ≠ 0 ∧ Tendsto (D.W.normalize a f) D.box.ranges (𝓝 c)
namespace JointFactor
theorem monomial (h : JointFactor D f) : D.Monomial f :=
  let ⟨a,_,hc,ht⟩ := h
  ⟨a,stable_of_limit ht hc⟩
theorem of_signed {K : GraphRules} (h : D.Monomial f) (hf : K.Signed D f) : JointFactor D f := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨T,_,ht⟩ := ha.first (hf.normalize a).asymptotic
  exact ⟨T.order,_,ht,T.limit.self_of_nhds⟩
theorem of_limit {c : ℝ} (hc : c ≠ 0) (h : Tendsto f D.box.ranges (𝓝 c)) : JointFactor D f := by
  refine ⟨0,c,hc,?_⟩
  rwa [D.W.normalize_zero]
theorem weight (a : Exponent D.n) : JointFactor D (D.W.monomial a) :=
  ⟨a,1,one_ne_zero,tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (div_self (D.W.pos _ _).ne').symm)⟩
theorem congr (h : JointFactor D f) (he : f =ᶠ[D.box.ranges] g) : JointFactor D g := by
  obtain ⟨a,c,hc,ht⟩ := h
  exact ⟨a,c,hc,ht.congr' (he.mono fun z hz => congrArg (· / D.W.monomial a z) hz)⟩
theorem mul (h : JointFactor D f) (k : JointFactor D g) : JointFactor D (f*g) := by
  obtain ⟨a,c,hc,ht⟩ := h
  obtain ⟨b,d,hd,he⟩ := k
  refine ⟨a+b,c*d,mul_ne_zero hc hd,(ht.mul he).congr' (Eventually.of_forall fun z => ?_)⟩
  simp only [Scales.normalize,D.W.add,Pi.mul_apply,Pi.div_apply,div_mul_div_comm]
theorem pull {p : E.box.X × E.box.Y → D.box.X × D.box.Y} (h : JointFactor D f)
    (ht : Tendsto p E.box.ranges D.box.ranges) (hw : ∀ a, JointFactor E (D.W.monomial a ∘ p)) :
    JointFactor E (f ∘ p) := by
  obtain ⟨a,c,hc,hu⟩ := h
  exact ((of_limit hc (hu.comp ht)).mul (hw a)).congr (Eventually.of_forall fun _ =>
    div_mul_cancel₀ _ (D.W.pos _ _).ne')
end JointFactor
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.JointFactor
section -- module Hilbert16.Insertion.Divisor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {K : GraphRules} {D : Chart} {f g : D.Scalar} {L : HitFloor}
theorem GraphRules.Signed.nonvanishing (hf : K.Signed D f) (hm : D.Monomial f) :
    ∀ᶠ z in D.box.nearby, f z ≠ 0 := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨A,_,hne⟩ := ha.first (hf.normalize a).asymptotic
  have ht := A.limit.self_of_nhds.eventually_ne hne
  apply eventually_bind.mpr
  filter_upwards [ht,hf.differentiated.analytic] with z hz hs
  exact hs.continuousAt.tendsto.eventually_ne (div_ne_zero_iff.mp hz).1
theorem GraphRules.Differential.inverse (T : K.Differential) (hf : K.Signed D f)
    (hm : D.Monomial f) : K.Signed D f⁻¹ := by
  obtain ⟨a,ha⟩ := hm
  have h := T.inv (hf.normalize a) ha
  have he : f⁻¹ = (D.W.monomial a)⁻¹ * (D.W.normalize a f)⁻¹ := by
    funext z
    change (f z)⁻¹ = (D.W.monomial a z)⁻¹ * (f z / D.W.monomial a z)⁻¹
    rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (D.W.pos _ _).ne',one_mul]
  rw [he]
  exact hf.from_mem ((K.algebra D).mul_mem (hf.inverse_weight a).mem h.mem)
public structure Divisor (D : Chart) (L : HitFloor) (f : D.Scalar) : Prop where
  joint : JointFactor D f
  visible : L.Visible (D.values f)
  nonzero : ∀ᶠ q in D.box.nearby, f q ≠ 0
namespace Divisor
theorem monomial (h : Divisor D L f) : D.Monomial f := h.joint.monomial
theorem of_signed (hf : K.Signed D f) (hm : D.Monomial f) (hv : L.Visible (D.values f)) :
    Divisor D L f := ⟨JointFactor.of_signed hm hf,hv,hf.nonvanishing hm⟩
theorem stable (hf : K.Signed D f) (hm : D.box.Stable f) : Divisor D L f :=
  of_signed hf (Chart.monomial_of_stable hm) (hm.visible L)
theorem unit : Divisor D L 1 :=
  ⟨JointFactor.of_limit one_ne_zero tendsto_const_nhds,
    Floor.visible_of_limit tendsto_const_nhds one_ne_zero,Eventually.of_forall fun _ => one_ne_zero⟩
theorem congr (h : Divisor D L f) (he : f =ᶠ[D.box.nearby] g) : Divisor D L g := by
  have he' := he.filter_mono D.box.ranges_le_nearby
  exact ⟨h.joint.congr he',h.visible.congr (D.box.hits.eventually he'),
    (he.and h.nonzero).mono fun _ h => h.1 ▸ h.2⟩
theorem mul (h : Divisor D L f) (k : Divisor D L g) : Divisor D L (f*g) :=
  ⟨h.joint.mul k.joint,h.visible.mul k.visible,
    (h.nonzero.and k.nonzero).mono fun _ h => mul_ne_zero h.1 h.2⟩
theorem weight (a : Exponent D.n) (hv : L.Visible (D.values (D.W.monomial a))) :
    Divisor D L (D.W.monomial a) :=
  ⟨JointFactor.weight a,hv,Eventually.of_forall fun _ => (D.W.pos _ _).ne'⟩
end Divisor
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Divisor
section -- module Hilbert16.Insertion.ContactJets
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)
public def sampleJet (f : B.Scalar) (j : ℕ) (v : B.Y) (i : ℕ) :=
  axial (fun y => f (B.x i,y)) j v (B.y i)
public def JetBound (f : B.Scalar) := ∀ j v, ∃ C : ℝ, ∀ᶠ i in atTop, ‖B.sampleJet f j v i‖ ≤ C
public def JetZero (f : B.Scalar) := ∀ j v, Tendsto (B.sampleJet f j v) atTop (𝓝 0)
variable {B} {f g : B.Scalar} {h : B.Y → ℝ}
theorem Limits.sample (t : B.Limits f h) (j : ℕ) (v : B.Y) :
    Tendsto (B.sampleJet f j v) atTop (𝓝 (axial h j v B.b)) := (t.jets j v).comp B.hits
theorem Limits.jetBound (t : B.Limits f h) : B.JetBound f :=
  fun j v => ⟨_,(t.sample j v).norm.eventually (eventually_le_nhds (lt_add_one _))⟩
theorem Limits.jetZero (t : B.Limits f (fun _ => 0)) : B.JetZero f := by
  intro j v
  simpa [axial] using t.sample j v
theorem Limits.vanishes (t : B.Limits f h) (u : B.JetZero f) : h =ᶠ[𝓝 B.b] 0 := by
  have ht (j : ℕ) (v : B.Y) : axial h j v B.b = 0 := tendsto_nhds_unique (t.sample j v) (u j v)
  by_contra hn
  obtain ⟨A,m,hm⟩ := t.direction_of_zero hn (by simpa using ht 0 0)
  apply (hm.data t).1
  have hh := ht m (A.e (0,1))
  rw [← A.read_coords B.b] at hh
  exact (A.axial_vertical h A.b A.t m).symm.trans hh
theorem JetZero.mul (hf : B.JetZero f) (hg : B.JetBound g)
    (ha : ∀ᶠ i in atTop, AnalyticAt ℝ f (B.atHit i))
    (hb : ∀ᶠ i in atTop, AnalyticAt ℝ g (B.atHit i)) : B.JetZero (f*g) := by
  intro k v
  let F := fun j i => (k.choose j : ℝ) * B.sampleJet f j v i * B.sampleJet g (k-j) v i
  have hi (j : ℕ) : Tendsto (F j) atTop (𝓝 0) := by
    have ht := (hf j v).const_mul (k.choose j : ℝ)
    rw [mul_zero] at ht
    exact ht.zero_mul_isBoundedUnder_le (hg _ _)
  have ht := tendsto_finsetSum (Finset.range (k+1)) fun j _ => hi j
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [ha,hb] with i ha hb
  let γ := fun t : ℝ => (B.x i,B.y i + t • v)
  have hx : AnalyticAt ℝ γ 0 := analyticAt_const.prod (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have he : γ 0 = B.atHit i := by simp [γ,atHit]
  exact (iteratedDeriv_mul (n := k) (ha.comp_of_eq hx he).contDiffAt (hb.comp_of_eq hx he).contDiffAt).symm
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Insertion.ContactJets
section -- module Hilbert16.Insertion.ContactOrder
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.GraphRules.Signed
open Elimination Box
variable {K : GraphRules} {D : Chart} {f : D.Scalar} (s : K.Signed D f)
include s
theorem order_of_jets (H : D.W.First f) (hb : D.box.JetBound f) : 0 ≤ H.order := by
  by_contra! hn
  let w := (D.W.monomial H.order)⁻¹
  have ht : D.box.Converges w (fun _ => 0) :=
    Eventually.of_forall fun y => tendsto_inv_atTop_zero.comp (D.W.large hn y)
  have h := (s.inverse_weight H.order).differentiated.limits analyticAt_const ht
  have hz := h.jetZero.mul hb (D.box.hits.eventually h.analytic) (D.box.hits.eventually s.differentiated.analytic)
  have h' := (s.normalize H.order).differentiated.limits H.analytic H.limit
  rw [Scales.normalize,div_eq_inv_mul] at h'
  exact H.nonzero (h'.vanishes hz)
theorem limits_of_jets (hb : D.box.JetBound f) :
    ∃ g, D.box.Converges f g ∧ D.box.Limits f g := by
  have ht : ∃ g, AnalyticAt ℝ g D.box.b ∧ D.box.Converges f g := by
    rcases s.differentiated.asymptotic with h | ⟨⟨H⟩⟩
    · exact ⟨fun _ => 0,analyticAt_const,h⟩
    rcases (s.order_of_jets H hb).eq_or_lt with he | hp
    · exact ⟨H.coeff,H.analytic,by simpa only [← he,Scales.normalize_zero] using H.limit⟩
    exact ⟨fun _ => 0,analyticAt_const,H.small hp⟩
  obtain ⟨g,hg,h⟩ := ht
  exact ⟨g,h,s.differentiated.limits hg h⟩
theorem bounded_of_jets (hb : D.box.JetBound f) : D.box.BoundedValues f :=
  bounded_of_limit (s.limits_of_jets hb).choose_spec.2.values
theorem limit_of_jets (hb : D.box.JetBound f) {c : ℝ} (ht : Tendsto (D.values f) atTop (𝓝 c)) :
    Tendsto f D.box.ranges (𝓝 c) := by
  obtain ⟨g,_,h⟩ := s.limits_of_jets hb
  rw [← tendsto_nhds_unique (h.values.comp D.box.hits) ht]
  exact h.values
end Hilbert16.Insertion.GraphRules.Signed
end
end -- module Hilbert16.Insertion.ContactOrder
section -- module Hilbert16.Insertion.Cleared
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {X : Type} (R : Subring (X → ℝ)) {D : Chart} (L : HitFloor) (p : D.box.X × D.box.Y → X)
public def Cleared (f : D.Scalar) :=
  ∃ u ∈ R, ∃ w ∈ R, Divisor D L (w ∘ p) ∧ f =ᶠ[D.box.nearby] (u/w) ∘ p
namespace Cleared
variable {R L p} {f g : D.Scalar}
theorem from_base {u : X → ℝ} (h : u ∈ R) : Cleared (D := D) R L p (u ∘ p) :=
  ⟨u,h,1,R.one_mem,Divisor.unit,by rw [div_one]⟩
theorem congr (h : Cleared R L p f) (he : f =ᶠ[D.box.nearby] g) : Cleared R L p g := by
  obtain ⟨u,hu,w,hw,hd,he'⟩ := h
  exact ⟨u,hu,w,hw,hd,he.symm.trans he'⟩
theorem add (h : Cleared R L p f) (k : Cleared R L p g) : Cleared R L p (f+g) := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,ha⟩ := k
  refine ⟨u*t + v*w,R.add_mem (R.mul_mem hu ht) (R.mul_mem hv hw),w*t,R.mul_mem hw ht,hd.mul hb,?_⟩
  filter_upwards [he,ha,hd.nonzero,hb.nonzero] with z hz hh hi hj
  dsimp only [comp_apply,Pi.add_apply,Pi.mul_apply,Pi.div_apply] at *
  rw [hz,hh]
  field_simp
theorem neg (h : Cleared R L p f) : Cleared R L p (-f) := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  refine ⟨-u,R.neg_mem hu,w,hw,hd,?_⟩
  filter_upwards [he] with z hz
  rw [Pi.neg_apply,hz]
  exact (neg_div _ _).symm
theorem mul (h : Cleared R L p f) (k : Cleared R L p g) : Cleared R L p (f*g) := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,ha⟩ := k
  refine ⟨u*v,R.mul_mem hu hv,w*t,R.mul_mem hw ht,hd.mul hb,?_⟩
  filter_upwards [he,ha] with z hz hh
  rw [Pi.mul_apply,hz,hh]
  exact div_mul_div_comm _ _ _ _
theorem inv (h : Cleared R L p f) (hf : Divisor D L f) : Cleared R L p f⁻¹ := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  refine ⟨w,hw,u,hu,(hf.mul hd).congr ?_,?_⟩
  · filter_upwards [he,hd.nonzero] with z hz hq
    rw [Pi.mul_apply,hz]
    exact div_mul_cancel₀ _ hq
  filter_upwards [he] with z hz
  rw [Pi.inv_apply,hz]
  exact inv_div _ _
public def ring (R : Subring (X → ℝ)) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Subring D.Scalar where
  carrier := {f | Cleared R L p f}
  zero_mem' := from_base R.zero_mem
  one_mem' := from_base R.one_mem
  neg_mem' := neg
  add_mem' := add
  mul_mem' := mul
theorem signed {K : GraphRules} (T : K.Differential) (W : K.WidthRules)
    (hk : ∀ u ∈ R, K.Signed D (u ∘ p)) (h : Cleared R L p f) : K.Signed D f := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  have hv := hk u hu
  have hm := T.inverse (hk w hw) hd.monomial
  have hj := hv.from_mem ((K.algebra D).mul_mem hv.mem hm.mem)
  rw [← div_eq_mul_inv] at hj
  exact GraphRules.Signed.germ W hj he.symm
end Cleared
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Cleared
section -- module Hilbert16.Insertion.ClearedDiff
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box Scales
variable {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar}
theorem derivative (hf : Cleared R L p f) (v : D.box.X × D.box.Y)
    (ha : ∀ u ∈ R, ∀ᶠ z in D.box.nearby, DifferentiableAt ℝ (u ∘ p) z)
    (hd : ∀ u ∈ R, Cleared R L p (diff (u ∘ p) v)) :
    Cleared R L p (diff f v) := by
  obtain ⟨u,hu,w,hw,hb,he⟩ := hf
  let a := u ∘ p
  let b := w ∘ p
  have hv := ((hd u hu).add (((from_base hu).mul (hd w hw)).mul ((from_base hw).inv hb)).neg).mul
    ((from_base hw).inv hb)
  apply hv.congr
  have hm : ∀ᶠ z in D.box.nearby, f =ᶠ[𝓝 z] a/b := by
    apply eventually_bind.mpr
    exact (eventually_bind.mp he).mono fun _ h => eventually_eventually_nhds.mpr h
  filter_upwards [ha u hu,ha w hw,hb.nonzero,hm] with z hu hw hn hh
  have hr : (a/b) * b =ᶠ[𝓝 z] a :=
    (hw.continuousAt.tendsto.eventually_ne hn).mono fun _ h => div_mul_cancel₀ _ h
  have hx := congrArg (fun q : D.box.X × D.box.Y →L[ℝ] ℝ => q v) (hr.fderiv_eq (𝕜 := ℝ))
  have hd' : DifferentiableAt ℝ (a/b) z := by rw [div_eq_mul_inv]; exact hu.mul (hw.inv hn)
  rw [fderiv_mul hd' hw,add_apply,smul_apply,smul_apply,← hh.fderiv_eq] at hx
  change a z / b z * diff b v z + b z * diff f v z = diff a v z at hx
  change (diff a v z + -(a z * diff b v z * (b z)⁻¹)) * (b z)⁻¹ = diff f v z
  change b z ≠ 0 at hn
  field_simp at hx ⊢
  linear_combination -hx
end Hilbert16.Insertion.Cleared
end
end -- module Hilbert16.Insertion.ClearedDiff
section -- module Hilbert16.Insertion.ClearedRing
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box Scales
variable {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar}
public structure Model (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Prop where
  constants : ∀ c, (fun _ => c) ∈ R
  analytic : ∀ u ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ (u ∘ p) z
  fields : ∀ v u, u ∈ R → Cleared R L p (diff (u ∘ p) v)
namespace Model
variable (h : Model R D L p)
public def germs : D.box.GermRing where
  ring := ring R L p
  germ := congr
  constants c := from_base (h.constants c)
include h
theorem smooth (hf : Cleared R L p f) : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f z := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := hf
  apply eventually_bind.mpr
  filter_upwards [(h.analytic u hu).filter_mono D.box.ranges_le_nearby,
    (h.analytic w hw).filter_mono D.box.ranges_le_nearby,hd.nonzero.filter_mono D.box.ranges_le_nearby,
    eventually_bind.mp he] with z hu hw hn he
  change f =ᶠ[𝓝 z] (u ∘ p)/(w ∘ p) at he
  exact ((hu.div hw hn).congr he.symm).eventually_analyticAt
theorem diff (hf : Cleared R L p f) (v) : Cleared R L p (Scales.diff f v) :=
  hf.derivative v (fun u hu => (h.analytic u hu).mono fun _ hs => hs.differentiableAt) (h.fields v)
theorem full (hf : Cleared R L p f) : f ∈ h.germs.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨hf,h.smooth hf⟩
  | succ _ ih => exact ⟨ih hf,fun v => ih (h.diff hf v)⟩
theorem jet (hf : Cleared R L p f) (k : ℕ) (v : D.box.Y) :
    Cleared R L p (Scales.jet f k v) := (GermRing.jet (h.full hf) k v 0).1
theorem mass (hf : Cleared R L p f) {A : D.box.Axis} {m} (C : A.Contacts f m) :
    Cleared R L p (GraphRules.preMass C) :=
  (ring R L p).sum_mem fun j _ => (ring R L p).pow_mem (h.jet hf j A.dir) (power m j)
end Model
end Hilbert16.Insertion.Cleared
end
end -- module Hilbert16.Insertion.ClearedRing
section -- module Hilbert16.Insertion.ClearedRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box
variable {X : Type} {R : Subring (X → ℝ)} {D E : Chart} {L U : HitFloor}
  {p : D.box.X × D.box.Y → X} {g : E.box.X × E.box.Y → D.box.X × D.box.Y} {f : D.Scalar}
public def Preserves (R : Subring (X → ℝ)) (D E : Chart) (L U : HitFloor)
    (p : D.box.X × D.box.Y → X) (g : E.box.X × E.box.Y → D.box.X × D.box.Y) :=
  ∀ w ∈ R, Divisor D L (w ∘ p) → Divisor E U (w ∘ p ∘ g)
theorem pull (hf : Cleared R L p f) (ht : Tendsto g E.box.nearby D.box.nearby)
    (hd : Preserves R D E L U p g) : Cleared R U (p ∘ g) (f ∘ g) := by
  obtain ⟨u,hu,w,hw,hb,he⟩ := hf
  exact ⟨u,hu,w,hw,hd w hw hb,ht.eventually he⟩
theorem Model.root {A : D.box.Axis} {t : A.rest.Scalar} {n : ℕ} (W : Scales A.rest n)
    (h : Model R D L p) (hf : Cleared R L p f) (hu : A.RootGraph f t)
    (hd : Preserves R D ⟨A.rest,n,W⟩ L U p (A.plan t)) :
    Model R ⟨A.rest,n,W⟩ U (p ∘ A.plan t) := by
  let E : Chart := ⟨A.rest,n,W⟩
  have ha := (h.smooth hf).filter_mono D.box.ranges_le_nearby
  obtain ⟨c,hc,ht⟩ := hu.derivative_limit ha
  let J := Scales.diff f (0,A.dir)
  have hs := stable_of_limit (ht.mono_left D.box.ranges_le_nearby) hc
  have hi : Cleared R L p J⁻¹ :=
    (h.diff hf _).inv ⟨JointFactor.of_limit hc (ht.mono_left D.box.ranges_le_nearby),hs.visible L,ht.eventually_ne hc⟩
  have hp {u : D.Scalar} (he : Cleared R L p u) :
      Cleared (D := E) R U (p ∘ A.plan t) (u ∘ A.plan t) := he.pull hu.nearby hd
  refine ⟨h.constants,?_,?_⟩
  · intro u hx
    filter_upwards [hu.near_analytic,hu.nearby.eventually (h.analytic u hx)] with z hc hz
    exact hz.comp ((A.analytic _).comp (analyticAt_id.prod hc))
  intro v u hx
  have hv := (hp ((h.diff hf (A.flat v)).neg.mul hi)).congr (hu.derivative ha v).symm
  have h₁ := hp (h.fields (A.flat v) u hx)
  have h₂ := hp (h.fields (0,A.dir) u hx)
  refine (h₁.add (hv.mul h₂)).congr ?_
  filter_upwards [hu.near_analytic,hu.nearby.eventually (h.analytic u hx)] with z hc hz
  exact (Axis.diff_plan hc.differentiableAt hz.differentiableAt v).symm
end Hilbert16.Insertion.Cleared
end
end -- module Hilbert16.Insertion.ClearedRoot
section -- module Hilbert16.Insertion.CentreDivisor
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {K : GraphRules} {D : Chart} {f : D.Scalar} {L : HitFloor}
theorem Divisor.represent (h : Divisor D L f) :
    ∃ (a : Exponent D.n) (c : ℝ), c ≠ 0 ∧ Tendsto (D.W.normalize a f) D.box.ranges (𝓝 c) ∧
      L.Visible (D.values (D.W.monomial a)) := by
  obtain ⟨a,c,hc,ht⟩ := h.joint
  refine ⟨a,c,hc,ht,?_⟩
  refine h.visible.factor (Floor.moderate_of_limit (ht.comp D.box.hits)) ?_
  exact Eventually.of_forall fun _ => (div_mul_cancel₀ _ (D.W.pos _ _).ne').symm
variable {α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
  (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {N : ℝ}
  (hw : ∀ᶠ i in atTop, |A.w F m i| ≤ N * L.r i)
include hg hf hw
theorem centre_visible (a : Exponent (M.n+1)) (hv : L.Visible (G.chart.values (G.W.monomial a))) :
    L.Visible (baseWidth C G a ∘ A.rest.atHit) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have ht := ((G.W.large h _).comp (StateGraph.embed_goes C)).comp A.rest.hits
    exact ⟨0,1,one_pos,(ht.eventually_ge_atTop 1).mono fun _ h => by
      rw [pow_zero,mul_one,Real.norm_eq_abs]; exact h.trans (le_abs_self _)⟩
  · rw [baseWidth,G.W.one]
    exact Floor.visible_of_limit tendsto_const_nhds one_ne_zero
  have hh : L.Visible (fun i => movedWidth C G a (A.rest.atHit i,A.w F m i)) :=
    hv.congr ((realize_hit C).mono fun _ hz => congrArg (G.W.monomial a) hz.symm)
  have hr := divisor_ratio C hg hf h A.rest.hits (Axis.w_limit C) hw (Or.inr hh)
  exact hh.factor (Floor.moderate_of_limit hr)
    (Eventually.of_forall fun _ => (div_mul_cancel₀ _ (G.W.pos _ _).ne').symm)
theorem Divisor.centre {H : StateGraph M A.rest} {u : B.Scalar}
    (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
    (h : Divisor G.chart L u) :
    Divisor H.chart L (u ∘ StateGraph.embed C) := by
  obtain ⟨a,c,hc,ht,hv⟩ := h.represent
  have hs := ht.comp (StateGraph.embed_goes C)
  have hb := centre_visible C hg hf hw a hv
  refine ⟨⟨a,c,hc,?_⟩,?_,(A.root_contact C).nearby.eventually h.nonzero⟩
  · refine hs.congr' ?_
    filter_upwards [StateGraph.aligned C he a] with z hz
    exact congrArg (u (StateGraph.embed C z) / ·) hz.symm
  exact ((Floor.visible_of_limit (hs.comp A.rest.hits) hc).mul hb).congr
    (Eventually.of_forall fun _ => div_mul_cancel₀ _ (G.W.pos _ _).ne')
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.CentreDivisor
section -- module Hilbert16.Insertion.ClearedCentre
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {X α : Type} {M : System α} {B : Box} {G : StateGraph M B}
  {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
  {K : GraphRules} (W : K.WidthRules) (hg : K.good G) (hf : K.Signed G.chart F)
  {L : HitFloor} {N : ℝ} (hw : ∀ᶠ i in atTop, |A.w F m i| ≤ N * L.r i)
  {H : StateGraph M A.rest} (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
  {R : Subring (X → ℝ)} {p : B.X × B.Y → X}
include W hg hf hw he
theorem Cleared.preserves_centre : Cleared.Preserves R G.chart H.chart L L p (StateGraph.embed C) := by
  have hb := W.slope (GraphRules.Signed.pivot C hf) (bounded_of_limit (A.root_contact C).base)
  exact fun _ _ hd => Divisor.centre C (W.tame G hg) hb hw he hd
theorem Cleared.Model.centre (h : Cleared.Model R G.chart L p) (ht : Cleared (D := G.chart) R L p F) :
    Cleared.Model R H.chart L (p ∘ StateGraph.embed C) ∧
      Cleared (D := H.chart) R L (p ∘ StateGraph.embed C) C.H := by
  have hd := Cleared.preserves_centre (R := R) (p := p) C W hg hf hw he
  refine ⟨h.root H.W (h.jet ht (m-1) A.dir) (A.root_contact C) hd,?_⟩
  rw [← GraphRules.preMass_eq (B := G.chart) C]
  exact (h.mass ht C).pull (A.root_contact C).nearby hd
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.ClearedCentre
end
namespace H16_SM
open scoped Classical Topology
public def m17 : Prop := type_of% @Hilbert16.Insertion.Cleared.Model.centre
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m17
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → H16_SM.m14 → H16_SM.m15 → H16_SM.m16 → H16_SM.m17 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
