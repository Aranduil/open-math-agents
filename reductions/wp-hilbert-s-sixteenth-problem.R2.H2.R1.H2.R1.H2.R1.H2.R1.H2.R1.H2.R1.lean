import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[7] wrapped on R_A. -/
section
variable [_ca : H16CutA]
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Defects.Track
private theorem le : ∀ {S : Set Real} {M : Real} {n : Nat} {i j : Fin (HAdd.hAdd n (1 : Nat))} {F : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real},Defects.Track S M F i → ∀ {k : Fin (HAdd.hAdd n (1 : Nat))} {u : Real},LE.le k j → Membership.mem S u → LE.le (F k u) (F j u) := @H16CutA.t12 _ca
end Hilbert16.Defects.Track
namespace Hilbert16.Elimination
private theorem analytic_vertical : ∀ {P : Type} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace Real P] {f : Prod P Real → Real} {q : Prod P Real},AnalyticAt Real f q → ∀ (k : Nat),AnalyticAt Real (vertical f k) q := @H16CutA.t138 _ca
end Hilbert16.Elimination
namespace Hilbert16.Elimination.Box.Axis
private theorem dim : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Eq (HAdd.hAdd (Elimination.Box.dim (rest A)) (1 : Nat)) (Elimination.Box.dim B) := @H16CutA.t32 _ca
private theorem put_limit : ∀ {B : Elimination.Box} (A : Elimination.Box.Axis B),Filter.Tendsto (put A) (SProd.sprod (Elimination.Box.ranges (rest A)) (nhds (t A))) (Elimination.Box.ranges B) := @H16CutA.t33 _ca
end Hilbert16.Elimination.Box.Axis
namespace Hilbert16.Elimination.Box.Axis.SectionWidth.Accurate
private theorem bounded : ∀ {D B : Elimination.Box} {F : Elimination.Box.Scalar B} {A : Elimination.Box.Axis B} {m : Nat} {C : Elimination.Box.Axis.Contacts A F m} {R : Elimination.Box.Axis.Calibrated C D} {E : Elimination.Box.Axis D} {T : Elimination.Box.Axis.SectionWidth C E},Elimination.Box.Axis.SectionWidth.Accurate T R → Elimination.Box.BoundedValues D (Elimination.Box.Axis.Calibrated.field R) := @H16CutA.t26 _ca
end Hilbert16.Elimination.Box.Axis.SectionWidth.Accurate
namespace Hilbert16.Elimination.Box.Change
private theorem large : ∀ {B D : Elimination.Box} (R : Elimination.Box.Change B D),Filter.Tendsto (comp (map R) (Elimination.Box.slice D)) (Elimination.Box.slices D) (Elimination.Box.ranges B) := @H16CutA.t35 _ca
end Hilbert16.Elimination.Box.Change
namespace Hilbert16.Elimination.Centre
private theorem coarse : ∀ {ι : Type} {l : Filter ι} {m : Nat} {L : Elimination.Floor l} (D : Elimination.Centre l m) {J M : Nat},LT.lt M J → Elimination.Floor.Within L J (w D) → Elimination.Floor.Within L (HAdd.hAdd (HMul.hMul M (HMul.hMul (2 : Nat) (Nat.factorial m))) (1 : Nat)) (H D) → Filter.Tendsto (fun (i : ι) => HDiv.hDiv (field D i) (HPow.hPow (Elimination.Floor.r L i) M)) l (nhds (0 : Real)) := @H16CutA.t55 _ca
end Hilbert16.Elimination.Centre
namespace Hilbert16.Elimination.Chart
private theorem basic : ∀ (B : Elimination.Chart) (a : Flags.Exponent (n B)),Unit B (Elimination.Scales.monomial (W B) a) a := @H16CutA.t67 _ca
end Hilbert16.Elimination.Chart
namespace Hilbert16.Elimination.Chart.Monomial
private theorem mul : ∀ {B : Elimination.Chart} {F G : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → Elimination.Chart.Monomial B G → Elimination.Chart.Monomial B (HMul.hMul F G) := @H16CutA.t64 _ca
private theorem pow : ∀ {B : Elimination.Chart} {F : Elimination.Chart.Scalar B},Elimination.Chart.Monomial B F → ∀ (k : Nat),Elimination.Chart.Monomial B (HPow.hPow F k) := @H16CutA.t65 _ca
end Hilbert16.Elimination.Chart.Monomial
namespace Hilbert16.Elimination.Floor
private theorem moderate_const : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] (c : E),Moderate D fun (x : ι) => c := @H16CutA.t103 _ca
private theorem moderate_of_bounded : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {B : Real},Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) B) l → Moderate D f := @H16CutA.t104 _ca
private theorem moderate_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Moderate D f := @H16CutA.t105 _ca
private theorem valid : ∀ {ι : Type} {l : Filter ι} (D : Elimination.Floor l),Filter.Eventually (fun (i : ι) => And (LT.lt (0 : Real) (r D i)) (LE.le (r D i) (1 : Real))) l := @H16CutA.t107 _ca
private theorem visible_of_limit : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {v : E},Filter.Tendsto f l (nhds v) → Ne v (0 : E) → Visible D f := @H16CutA.t108 _ca
private theorem visible_r : ∀ {ι : Type} {l : Filter ι} (D : Elimination.Floor l),Visible D (r D) := @H16CutA.t109 _ca
private theorem within_of_ratio : ∀ {ι : Type} {l : Filter ι} {L : Elimination.Floor l} {f : ι → Real} {n : Nat} {u : Real},Filter.Tendsto (fun (i : ι) => HDiv.hDiv (f i) (HPow.hPow (r L i) n)) l (nhds u) → Within L n f := @H16CutA.t110 _ca
end Hilbert16.Elimination.Floor
namespace Hilbert16.Elimination.Floor.Moderate
private theorem add : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Elimination.Floor.Moderate D fun (i : ι) => HAdd.hAdd (f i) (g i) := @H16CutA.t76 _ca
private theorem apply : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} [inst_2 : NormedSpace Real E] [inst_3 : NormedSpace Real F] {A : ι → ContinuousLinearMap (RingHom.id Real) E F},Elimination.Floor.Moderate D A → Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D fun (i : ι) => DFunLike.coe (A i) (f i) := @H16CutA.t77 _ca
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Moderate D f → Filter.EventuallyEq l f g → Elimination.Floor.Moderate D g := @H16CutA.t78 _ca
private theorem norm : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D fun (i : ι) => Norm.norm (f i) := @H16CutA.t79 _ca
private theorem of_le : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {g : ι → F},Elimination.Floor.Moderate D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (g i)) (Norm.norm (f i))) l → Elimination.Floor.Moderate D g := @H16CutA.t80 _ca
private theorem product : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H},Elimination.Floor.Moderate D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Moderate D z := @H16CutA.t82 _ca
end Hilbert16.Elimination.Floor.Moderate
namespace Hilbert16.Elimination.Floor.Negligible
private theorem congr : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Negligible D f → Filter.EventuallyEq l f g → Elimination.Floor.Negligible D g := @H16CutA.t84 _ca
private theorem div : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f g : ι → Real},Elimination.Floor.Negligible D f → Elimination.Floor.Visible D g → Elimination.Floor.Negligible D fun (i : ι) => HDiv.hDiv (f i) (g i) := @H16CutA.t85 _ca
private theorem product : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} {F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedAddCommGroup F] {f : ι → E} {H : Type} [inst_2 : NormedAddCommGroup H] {g : ι → F} {z : ι → H},Elimination.Floor.Negligible D f → Elimination.Floor.Moderate D g → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (z i)) (HMul.hMul (Norm.norm (f i)) (Norm.norm (g i)))) l → Elimination.Floor.Negligible D z := @H16CutA.t88 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Negligible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Negligible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t89 _ca
private theorem zero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Negligible D f → Filter.Tendsto f l (nhds (0 : Real)) := @H16CutA.t90 _ca
end Hilbert16.Elimination.Floor.Negligible
namespace Hilbert16.Elimination.Floor.Visible
private theorem factor : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v w : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Moderate D v → Filter.Eventually (fun (i : ι) => Eq (u i) (HMul.hMul (v i) (w i))) l → Elimination.Floor.Visible D w := @H16CutA.t92 _ca
private theorem inverse : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → Elimination.Floor.Moderate D fun (i : ι) => Inv.inv (f i) := @H16CutA.t93 _ca
private theorem mul : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u v : ι → Real},Elimination.Floor.Visible D u → Elimination.Floor.Visible D v → Elimination.Floor.Visible D fun (i : ι) => HMul.hMul (u i) (v i) := @H16CutA.t94 _ca
private theorem nonzero : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => Ne (f i) (0 : E)) l := @H16CutA.t95 _ca
private theorem of_le : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f g : ι → E},Elimination.Floor.Visible D f → Filter.Eventually (fun (i : ι) => LE.le (Norm.norm (f i)) (Norm.norm (g i))) l → Elimination.Floor.Visible D g := @H16CutA.t97 _ca
private theorem of_pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {u : ι → Real} {n : Nat},(Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (u i) n) → LT.lt (0 : Nat) n → Filter.Tendsto u l (nhds (0 : Real)) → Elimination.Floor.Visible D u := @H16CutA.t98 _ca
private theorem pow : ∀ {ι : Type} {l : Filter ι} {D : Elimination.Floor l} {f : ι → Real},Elimination.Floor.Visible D f → ∀ (k : Nat),Elimination.Floor.Visible D fun (i : ι) => HPow.hPow (f i) k := @H16CutA.t100 _ca
private theorem pull : ∀ {ι : Type} {κ : Type} {l : Filter ι} {k : Filter κ} {D : Elimination.Floor l} {E : Type} [inst : NormedAddCommGroup E] {f : ι → E} {s : κ → ι},Elimination.Floor.Visible D f → ∀ (hs : Filter.Tendsto s k l),Elimination.Floor.Visible (Elimination.Floor.pull D hs) (comp f s) := @H16CutA.t101 _ca
end Hilbert16.Elimination.Floor.Visible
namespace Hilbert16.Elimination.Scales.Differentiated
private theorem bounded : ∀ {B : Elimination.Box} {n : Nat} {W : Elimination.Scales B n} {F : Elimination.Box.Scalar B},Elimination.Scales.Differentiated W F → Elimination.Box.BoundedValues B F → Exists fun (g : Elimination.Box.Y B → Real) => And (Elimination.Box.Converges B F g) (Elimination.Box.Limits B F g) := @H16CutA.t115 _ca
end Hilbert16.Elimination.Scales.Differentiated
namespace Hilbert16.Expansion.Decays
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags
private theorem controls_of_remainder : ∀ {β : Type} {g : Filter β} {x y : β → Real} {c : Real},LT.lt (0 : Real) c → Filter.Tendsto y g Filter.atTop → Asymptotics.IsLittleO g (HSub.hSub x (HSMul.hSMul c y)) y → And (Filter.Eventually (fun (a : β) => And (LE.le (HMul.hMul (HDiv.hDiv c (2 : Real)) (y a)) (x a)) (LE.le (x a) (HMul.hMul (HMul.hMul (2 : Real) c) (y a)))) g) (Asymptotics.IsBigO g y x) := @H16CutA.t402 _ca
private theorem estimate : ∀ {β : Type} {g : Filter β} {w x d t : β → Real} {k : Nat} {f : β → Complex → Complex},Width g w d → RateBounds g x d → Filter.Eventually (fun (p : Prod β Real) => AnalyticAt Complex (f (Prod.fst p)) (point (t (Prod.fst p)) (Prod.snd p))) (slab g w) → Vertical g w (scan f t) x d → LogJet k (slab g w) Prod.snd (comp (scan f t) Prod.fst) (comp x Prod.fst) → Exists fun (K : Real) => And (LT.lt (0 : Real) K) (∀ (ε : Real),GT.gt ε (0 : Real) → Filter.Eventually (fun (p : Prod β Real) => Estimate (f (Prod.fst p)) (point (t (Prod.fst p)) (Prod.snd p)) (x (Prod.fst p)) (d (Prod.fst p)) k K ε) (slab g w)) := @H16CutA.t407 _ca
private theorem hasDerivAt_point : ∀ {f : Complex → Complex} {u v : Real},DifferentiableAt Complex f (point u v) → HasDerivAt (fun (t : Real) => f (point u t)) (HMul.hMul Complex.I (deriv f (point u v))) v := @H16CutA.t408 _ca
private theorem iteratedDeriv_line : ∀ {f : Complex → Complex} {s : Real → Complex} {e : Complex} {v : Real},(∀ (t : Real),HasDerivAt s e t) → AnalyticAt Complex f (s v) → ∀ (k : Nat),Eq (iteratedDeriv k (comp f s) v) (HMul.hMul (HPow.hPow e k) (iteratedDeriv k f (s v))) := @H16CutA.t409 _ca
private theorem negative_log_grows : ∀ {α : Type} {l : Filter α} {t : α → Real},Filter.Tendsto t l (nhds (0 : Real)) → Filter.Eventually (fun (a : α) => Ne (t a) (0 : Real)) l → Filter.Tendsto (Neg.neg (log t)) l Filter.atTop := @H16CutA.t410 _ca
private theorem point_deriv : ∀ (u v : Real),HasDerivAt (point u) Complex.I v := @H16CutA.t412 _ca
@[simp] private theorem point_zero : ∀ (u : Real),Eq (point u (0 : Real)) (Complex.ofReal u) := @H16CutA.t413 _ca
private theorem sameHeight_of_log : ∀ {α : Type} {l : Filter α} {x y : α → Real},Filter.Tendsto x l Filter.atTop → Filter.Tendsto y l Filter.atTop → Asymptotics.IsLittleO l y x → Asymptotics.IsBigO l (log x) y → SameHeight l x y := @H16CutA.t414 _ca
private theorem signed_eq_abs : ∀ {v t : Real},LE.le (0 : Real) (signed v t) → Eq (signed v t) (abs t) := @H16CutA.t415 _ca
private theorem slab_width : ∀ {β : Type} {g : Filter β} {w : β → Real},Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (Prod.snd p)) (w (Prod.fst p))) (slab g w) := @H16CutA.t416 _ca
private theorem tendsto_of_span : ∀ {α : Type} {l : Filter α} {S : Set (α → Real)} {x : α → Real},(∀ (y : α → Real),Membership.mem S y → Exists fun (c : Real) => Filter.Tendsto y l (nhds c)) → Membership.mem (Submodule.span Real S) x → Exists fun (c : Real) => Filter.Tendsto x l (nhds c) := @H16CutA.t418 _ca
private theorem zero_width : ∀ {β : Type} (g : Filter β) (x : β → Real),Width g (0 : β → Real) x := @H16CutA.t419 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Frame.Decided
private theorem heightOrder : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α},Flags.Frame.Decided f l → Flags.Frame.HeightOrder f l := @H16CutA.t165 _ca
end Hilbert16.Flags.Frame.Decided
namespace Hilbert16.Flags.Frame.Saturated
private theorem records : ∀ {α : Type} {f : Flags.Frame α} {u : Ultrafilter α},Flags.Frame.Saturated f (Ultrafilter.toFilter u) → Flags.Frame.Valid f (Ultrafilter.toFilter u) → Flags.Records (Ultrafilter.toFilter u) fun (k : Filter α) => Filter.NeBot k → And (Flags.Frame.Saturated f k) (Flags.Frame.Decided f k) := @H16CutA.t173 _ca
end Hilbert16.Flags.Frame.Saturated
namespace Hilbert16.Flags.Layout
private theorem exists_fixed : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n),Exists fun (M : Real) => Fixed L M := @H16CutA.t336 _ca
private theorem extent_pos : ∀ (M : Real),LT.lt (0 : Real) (extent M) := @H16CutA.t338 _ca
private theorem path_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Eq (path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (path L a b i s)) := @H16CutA.t354 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Approach
private theorem anchors : ∀ {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real},Flags.Layout.Approach L m a u → ∀ [Filter.NeBot l],Filter.Eventually (fun (x : β) => Flags.Layout.FixedAnchor L (a x)) m := @H16CutA.t205 _ca
private theorem comp : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real} {π : γ → β},Flags.Layout.Approach L m a u → Filter.Tendsto π s m → Flags.Layout.Approach L s (comp a π) (comp u π) := @H16CutA.t206 _ca
private theorem forward : ∀ {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u v : β → Real},Flags.Layout.Approach L m a u → ∀ {C : Real},Filter.Eventually (fun (x : β) => LE.le (HSub.hSub (u x) C) (v x)) m → Flags.Layout.Approach L m a v := @H16CutA.t207 _ca
end Hilbert16.Flags.Layout.Approach
namespace Hilbert16.Flags.Layout.Fixed
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
private theorem real_bounds : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {r : Fin (HAdd.hAdd n (1 : Nat))} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → ∀ {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.dep L r → Filter.Eventually (fun (a : β) => And (LE.le (Flags.Layout.Ray.F R r a) (HMul.hMul M (Flags.Layout.Ray.Z R (Flags.Layout.child L r) a))) (LE.le (Flags.Layout.Ray.Z R (Flags.Layout.child L r) a) (HMul.hMul M (Flags.Layout.Ray.F R r a)))) g := @H16CutA.t223 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Flags.Layout.Geometry
private theorem at_height : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → ∀ {u : Real},LE.le (Neg.neg B) u → Flags.SideSegment (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) C (Flags.Layout.rate L a b i u) ε := @H16CutA.t226 _ca
private theorem band_geometry : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B A K : Real},Flags.Layout.Geometry L a b i B (2 : Real) A K (1 : Real) → Filter.Tendsto (Flags.Layout.realPath L a b i) Filter.atTop Filter.atTop → (∀ (u : Real),LE.le (Neg.neg B) u → Flags.SideInterval (Flags.Layout.phase L a b i u) (Flags.Layout.sideRe L a b i A K u) (Flags.Layout.rate L a b i u) (Flags.Layout.velocity L a b i u)) → (∀ (s : Complex),Membership.mem (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) s → And (LE.le (4 : Real) (Complex.re (Flags.Layout.path L a b i s))) (LE.le (HSub.hSub (Flags.Layout.realPath L a b i (Complex.re s)) (1 : Real)) (Complex.re (Flags.Layout.path L a b i s)))) → (∀ (s : Complex),Membership.mem (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) s → LE.le (abs (Complex.im (Flags.Layout.path L a b i s))) (HDiv.hDiv Real.pi (2 : Real)) → LE.le (Complex.re (Flags.Layout.sideFn L a b i A K s)) (Real.exp (Complex.re (Flags.Layout.path L a b i s)))) → ∀ (m : Nat),Flags.Layout.pathBandGeometry L a b i B A K m := @H16CutA.t227 _ca
private theorem env_strip : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B A K : Real},Flags.Layout.Geometry L a b i B (2 : Real) A K (1 : Real) → ∀ {s : Complex},Membership.mem (Flags.envelope (Neg.neg B) (Flags.Layout.rate L a b i)) s → And (AnalyticAt Complex (Flags.Layout.path L a b i) s) (And (AnalyticAt Complex (Flags.Layout.sideFn L a b i A K) s) (And (Eq (Flags.Layout.path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (Flags.Layout.path L a b i s))) (Eq (Flags.Layout.sideFn L a b i A K (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (Flags.Layout.sideFn L a b i A K s))))) := @H16CutA.t230 _ca
end Hilbert16.Flags.Layout.Geometry
namespace Hilbert16.Flags.Layout.Ray
private theorem in_sector : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} (R : Flags.Layout.Ray L g),Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (angle R i p)) (HDiv.hDiv Real.pi (2 : Real))) (sector R w i) := @H16CutA.t306 _ca
private theorem later_re : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (A : Real) (p : Prod β Real),Eq (Complex.re (Flags.sample (later R i A) p)) (HMul.hMul A (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => realZ R j p)) := @H16CutA.t307 _ca
private theorem realZ_eq : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (p : Prod β Real),Eq (realZ R i p) (HMul.hMul (Norm.norm (Flags.sample (cZ R i) p)) (Real.cos (angle R i p))) := @H16CutA.t308 _ca
private theorem side_re : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (A K : Real) (p : Prod β Real),Eq (Complex.re (Flags.sample (side R i A K) p)) (HSub.hSub (HSub.hSub (realZ R i p) (Complex.re (Flags.sample (later R i A) p))) (Complex.re (Flags.sample (corr R i K) p))) := @H16CutA.t311 _ca
private theorem vertical_path : ∀ {α : Type} {β : Type} {g : Filter β} {w : β → Real} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))),Eq (Slice.path (vertical R w) i) (comp (Flags.scan (pathAt R i) (height R)) Prod.fst) := @H16CutA.t312 _ca
end Hilbert16.Flags.Layout.Ray
namespace Hilbert16.Flags.Layout.Ray.Slice
private theorem bounds : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {m : Nat} (S : Flags.Layout.Ray.Slice R w q),Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → Flags.Layout.dep L j → Flags.Jet m q (time S) (test S j) (1 : γ → Real) (1 : γ → Real)) → Bounds S m i := @H16CutA.t272 _ca
private theorem exp_bound : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {m : Nat} {i : Fin (HAdd.hAdd n (1 : Nat))} (S : Flags.Layout.Ray.Slice R w q),Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Bounds S m i → Flags.LogJet m q (time S) (fun (a : γ) (v : Real) => Complex.exp (path S i a v)) (comp (Flags.Layout.Ray.Z R i) (idx S)) := @H16CutA.t273 _ca
private theorem holo_at : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {i : Fin (HAdd.hAdd n (1 : Nat))} {M : Real} (S : Flags.Layout.Ray.Slice R w q) {B : β → Real},Filter.Eventually (fun (a : β) => And (Flags.Layout.Holo L (B a) M (Flags.Layout.Ray.test R a)) (LE.le (Neg.neg (B a)) (Flags.Layout.Ray.height R a))) g → Filter.Tendsto w g (nhds (0 : Real)) → Flags.Layout.dep L i → ∀ (m : Nat),Flags.Jet m q (time S) (test S i) (1 : γ → Real) (1 : γ → Real) := @H16CutA.t275 _ca
private theorem tends : ∀ {α : Type} {β : Type} {γ : Type} {g : Filter β} {q : Filter γ} {w : β → Real} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} (S : Flags.Layout.Ray.Slice R w q),Filter.Tendsto (idx S) q g := @H16CutA.t279 _ca
end Hilbert16.Flags.Layout.Ray.Slice
namespace Hilbert16.Flags.Layout.Ray.Slice.Bounds
private theorem real_gap : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) i → Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) j → Filter.Eventually (fun (a : β) => Flags.PointRate (HSub.hSub (Flags.Layout.Ray.realFn R i a) (Flags.Layout.Ray.realFn R j a)) (Flags.Layout.Ray.height R a)) g := @H16CutA.t269 _ca
private theorem real_value : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) i → Flags.Layout.Ray.Smooth R → Filter.Eventually (fun (a : β) => Flags.PointRate (Flags.Layout.Ray.realFn R i a) (Flags.Layout.Ray.height R a)) g := @H16CutA.t270 _ca
end Hilbert16.Flags.Layout.Ray.Slice.Bounds
namespace Hilbert16.Flags.Layout.Ray.Smooth
private theorem D_bigO : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → LE.le j i → Asymptotics.IsBigO g (Flags.Layout.Ray.D R j) (Flags.Layout.Ray.D R i) := @H16CutA.t280 _ca
private theorem D_grows : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Filter.Tendsto (Flags.Layout.Ray.D R i) g Filter.atTop := @H16CutA.t281 _ca
private theorem adjacent_eight : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Ne i (0 : Fin (HAdd.hAdd n (1 : Nat))) → Filter.Eventually (fun (a : β) => LE.le (Flags.Layout.Ray.gapD R i a) (HMul.hMul (HMul.hMul (8 : Real) (Flags.Layout.Ray.G R i a)) (Flags.Layout.Ray.D R (Flags.Layout.prev i) a))) g := @H16CutA.t282 _ca
private theorem analytic_slab : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => ∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → Flags.Layout.dep L j → AnalyticAt Complex (Flags.Layout.Ray.test R (Prod.fst p) j) (Flags.point (Flags.Layout.Ray.height R (Prod.fst p)) (Prod.snd p))) (Flags.slab g w) → Filter.Eventually (fun (p : Prod β Real) => ∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → AnalyticAt Complex (Flags.Layout.path L (Flags.Layout.Ray.anchor R (Prod.fst p)) (Flags.Layout.Ray.test R (Prod.fst p)) j) (Flags.point (Flags.Layout.Ray.height R (Prod.fst p)) (Prod.snd p))) (Flags.slab g w) := @H16CutA.t284 _ca
private theorem angular : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Flags.Layout.Ray.Angular R w i := @H16CutA.t285 _ca
private theorem child_taylor : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {w : β → Real} {r : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Flags.Layout.dep L r → Flags.Width g w (Flags.Layout.Ray.D R (Flags.Layout.child L r)) → Flags.Layout.Ray.Controlled R w (Flags.Layout.child L r) → (∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.dep L i → Flags.Jet (2 : Nat) (Flags.slab g w) Prod.snd (Flags.Layout.Ray.Slice.test (Flags.Layout.Ray.vertical R w) i) (1 : Prod β Real → Real) (1 : Prod β Real → Real)) → Filter.Eventually (fun (a : β) => Filter.EventuallyEq (nhds (0 : Real)) (fun (v : Real) => Complex.re (Flags.Layout.Ray.P R r a (Neg.neg v))) (Flags.realPart (Flags.Layout.Ray.P R r) a)) g → Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (HSub.hSub (Complex.re (Flags.sample (Flags.Layout.Ray.P R r) p)) (Flags.Layout.Ray.F R r (Prod.fst p)))) (HMul.hMul (HPow.hPow (Flags.Layout.Ray.F R r (Prod.fst p)) (9 / 8 : Real)) (HPow.hPow (Prod.snd p) (2 : Nat)))) (Flags.slab g w) := @H16CutA.t286 _ca
private theorem correction_buffer : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (U : Real),Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → And (LT.lt (0 : Real) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (LE.le (Flags.Layout.Ray.margin R i U (Prod.fst p)) (Complex.re (Flags.sample (Flags.Layout.Ray.corr R i K) p)))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t287 _ca
private theorem dep_dominant : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {r : Fin (HAdd.hAdd n (1 : Nat))} {M A : Real} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} {w : β → Real} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Layout.Fixed L M → LE.le M A → Flags.Layout.dep L r → ∀ (B U : Real),Flags.Width g w (Flags.Layout.Ray.D R (Flags.Layout.child L r)) → Flags.Layout.Ray.Controlled R w (Flags.Layout.child L r) → Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R (Flags.Layout.child L r) A K) p)) → LE.le (Neg.neg B) (Complex.re (Flags.sample (Flags.Layout.Ray.B R r) p)) → LE.le (HMul.hMul (HMul.hMul (16 : Real) (Real.cos (Flags.Layout.Ray.angle R (Flags.Layout.child L r) p))) (Flags.Layout.Ray.Z R (Flags.Layout.child L r) (Prod.fst p))) (HMul.hMul M (Complex.re (Flags.sample (Flags.Layout.Ray.P R r) p)))) (Flags.Layout.Ray.sector R w (Flags.Layout.child L r)) := @H16CutA.t289 _ca
private theorem later_sum_nonneg : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => LE.le (0 : Real) (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.Ray.realZ R j p)) (Flags.Layout.Ray.sector R w i) := @H16CutA.t291 _ca
private theorem nesting : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Tendsto (fun (p : Prod β Real) => HMul.hMul (Flags.Layout.Ray.D R j (Prod.fst p)) (Real.cos (Flags.Layout.Ray.angle R j p))) (Flags.Layout.Ray.sector R w i) Filter.atTop := @H16CutA.t292 _ca
private theorem rates : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.Ray.Rates R i := @H16CutA.t295 _ca
private theorem realZ_bounds : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (HMul.hMul (HDiv.hDiv (Flags.Layout.Ray.Z R i (Prod.fst p)) (2 : Real)) (Real.cos (Flags.Layout.Ray.angle R i p))) (Flags.Layout.Ray.realZ R i p)) (LE.le (Flags.Layout.Ray.realZ R i p) (HMul.hMul (HMul.hMul (2 : Real) (Flags.Layout.Ray.Z R i (Prod.fst p))) (Real.cos (Flags.Layout.Ray.angle R i p))))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t296 _ca
private theorem relative_phase : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => Flags.PhaseComparison (Flags.Layout.Ray.angle R i p) (Flags.Layout.Ray.angle R j p) (Flags.Layout.Ray.D R i (Prod.fst p)) (Flags.Layout.Ray.D R j (Prod.fst p))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t297 _ca
private theorem side_inside : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {ε : Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → LT.lt (0 : Real) ε → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (A : Real),Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),LE.le (2 : Real) K → And (LT.lt (0 : Real) (HDiv.hDiv (Flags.Layout.Ray.realZ R i p) (2 : Real))) (LE.le (HDiv.hDiv (Flags.Layout.Ray.realZ R i p) (2 : Real)) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p)))) (Flags.Layout.Ray.inside R w i ε) := @H16CutA.t299 _ca
private theorem side_interval : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Flags.Layout.Ray.Controlled R (Flags.Layout.Ray.strip R i (2 : Real)) i → ∀ {A : Real},LE.le (0 : Real) A → ∀ (U : Real),Filter.Eventually (fun (a : β) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → Flags.SideInterval (Flags.Layout.Ray.phaseFn R i a) (Flags.Layout.Ray.profile R i A K a) (Flags.Layout.Ray.D R i a) (Flags.Layout.Ray.W R i a)) g := @H16CutA.t300 _ca
private theorem side_poly : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {j : Fin (HAdd.hAdd n (1 : Nat))} {A U : Real} {N : Nat} [Filter.NeBot l] {R : Flags.Layout.Ray L g} {w : β → Real},Flags.Layout.Ray.Smooth R → LE.le (0 : Real) A → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N) → Flags.Width g w (Flags.Layout.Ray.D R j) → Flags.Layout.Ray.Controlled R w j → Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → And (LE.le (Complex.re (Flags.sample (Flags.Layout.Ray.side R j A K) p)) (Flags.Layout.Ray.realZ R j p)) (LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R j A K) p)) → LE.le (1 : Real) (HMul.hMul (HMul.hMul (2 : Real) (Real.cos (Flags.Layout.Ray.angle R j p))) (HPow.hPow (Flags.Layout.Ray.F R j (Prod.fst p)) N)))) (Flags.Layout.Ray.sector R w j) := @H16CutA.t302 _ca
private theorem side_segment : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {ε A C : Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → LT.lt (HDiv.hDiv Real.pi (2 : Real)) C → Flags.Layout.Ray.Controlled R (Flags.Layout.Ray.strip R i C) i → LT.lt (0 : Real) ε → LE.le (0 : Real) A → ∀ (U : Real),Filter.Eventually (fun (a : β) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → Flags.SideSegment (Flags.Layout.Ray.phaseFn R i a) (Flags.Layout.Ray.profile R i A K a) C (Flags.Layout.Ray.D R i a) ε) g := @H16CutA.t303 _ca
private theorem width : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g (fun (a : β) => HDiv.hDiv C (Flags.Layout.Ray.D R i a)) (Flags.Layout.Ray.D R i) := @H16CutA.t304 _ca
end Hilbert16.Flags.Layout.Ray.Smooth
namespace Hilbert16.Flags.LogJet
private theorem small : ∀ {β : Type} {g : Filter β} {t x : β → Real} {F : Flags.VPath β} {m k : Nat},Flags.LogJet m g t F x → Filter.Tendsto x g Filter.atTop → ∀ {ε : Real},LT.lt (0 : Real) ε → LE.le k m → Asymptotics.IsLittleO g (Flags.jet t F k) fun (a : β) => HPow.hPow (x a) (HAdd.hAdd (1 : Real) ε) := @H16CutA.t358 _ca
end Hilbert16.Flags.LogJet
namespace Hilbert16.Flags.PointRate
private theorem grows : ∀ {F : Real → Real} {A : Real},(∀ (u : Real),LE.le A u → Flags.PointRate F u) → Filter.Tendsto F Filter.atTop Filter.atTop := @H16CutA.t362 _ca
private theorem rate_grows : ∀ {F : Real → Real} {A : Real},(∀ (u : Real),LE.le A u → Flags.PointRate F u) → Filter.Tendsto (deriv F) Filter.atTop Filter.atTop := @H16CutA.t363 _ca
end Hilbert16.Flags.PointRate
namespace Hilbert16.Flags.Records
private theorem extract : ∀ {α : Type} {l : Filter α} {P : Filter α → Prop} [Filter.NeBot l] {a : Nat → α},LE.le l (Filter.map a Filter.atTop) → Flags.Records l P → Exists fun (σ : Nat → Nat) => And (StrictMono σ) (P (Filter.map (comp a σ) Filter.atTop)) := @H16CutA.t369 _ca
end Hilbert16.Flags.Records
namespace Hilbert16.Flags.Vertical
private theorem norm_bounds : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β},Flags.Vertical g w F x d → Filter.Tendsto x g Filter.atTop → Flags.Width g w d → ∀ (M : Real),Filter.Eventually (fun (p : Prod β Real) => And (LE.le M (Complex.re (Flags.sample F p))) (And (LE.le (HDiv.hDiv (x (Prod.fst p)) (2 : Real)) (Norm.norm (Flags.sample F p))) (LE.le (Norm.norm (Flags.sample F p)) (HMul.hMul (2 : Real) (x (Prod.fst p)))))) (Flags.slab g w) := @H16CutA.t394 _ca
private theorem phase_size : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β},Flags.Vertical g w F x d → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (0 : Real) (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p)))) (And (LE.le (HDiv.hDiv (HMul.hMul (abs (Prod.snd p)) (d (Prod.fst p))) (2 : Real)) (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p)))) (LE.le (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p))) (HMul.hMul (2 : Real) (HMul.hMul (abs (Prod.snd p)) (d (Prod.fst p))))))) (Flags.slab g w) := @H16CutA.t396 _ca
private theorem real_error : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real},Flags.Vertical g w F x d → (Asymptotics.IsBigO g (HMul.hMul w d) fun (x : β) => (1 : Real)) → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.re (Flags.sample F p)) (x (Prod.fst p))) (Flags.slab g w) (nhds (0 : Real)) := @H16CutA.t398 _ca
end Hilbert16.Flags.Vertical
namespace Hilbert16.Flags.Width
private theorem mono : ∀ {β : Type} {g : Filter β} {w d e : β → Real},Flags.Width g w d → Asymptotics.IsBigO g e d → Flags.Width g w e := @H16CutA.t399 _ca
private theorem zero : ∀ {β : Type} {g : Filter β} {w d : β → Real},Flags.Width g w d → Filter.Tendsto d g Filter.atTop → Filter.Tendsto w g (nhds (0 : Real)) := @H16CutA.t400 _ca
end Hilbert16.Flags.Width
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
section -- module Hilbert16.Flags.Trim
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer
open Flags Flags.Layout
public def Support.upper (S : Support) : Support := ⟨S.set ∩ Ici 0,S.finite.mono inter_subset_left⟩
lemma Support.upper_cut (S : Support) (d : ℝ) : S.upper.cut d = (S.cut d).filter (fun t => 0 ≤ t) := by
  ext t; simp [upper,and_assoc,and_comm]
namespace Tree
variable {Y : Type} {n q : ℕ} {D : Tree n Y q} {J : Set Y}
public def trim : {q : ℕ} → Tree n Y q → Tree n Y q
  | 0,D => D
  | _+1,D => .step D.root D.support.upper
      (fun t => if t < 0 then 0 else if t = 0 then trim (D.next 0) else D.next t)
@[simp] lemma trim_root (D : Tree n Y q) : D.trim.root = D.root := by cases q <;> rfl
@[simp] lemma trim_center (D : Tree n Y (q+1)) : D.trim.next 0 = (D.next 0).trim := by simp [trim,next]
lemma trim_next_neg (D : Tree n Y (q+1)) {t : ℝ} (ht : t < 0) : D.trim.next t = 0 := by simp [trim,next,ht]
lemma trim_next_pos (D : Tree n Y (q+1)) {t : ℝ} (ht : 0 < t) : D.trim.next t = D.next t := by
  simp [trim,next,ht.not_gt,ht.ne']
@[simp] lemma trim_zero : (0 : Tree n Y q).trim = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [trim,zero_step]
    congr 1
    · apply Support.ext; intro t; simp [support,Support.upper]
    funext t
    simp [next,ih]
@[simp] lemma trim_centerValue (D : Tree n Y q) : D.trim.centerValue = D.centerValue := by
  induction q with
  | zero => rfl
  | succ q ih => rw [centerValue,trim_center,ih]; rfl
theorem Cleared.trim_array (hv : D.Cleared J 0) (w : List ℝ) : EqOn (D.trim.array w) (D.array w) J := by
  induction q generalizing w with
  | zero => exact fun _ _ => rfl
  | succ q ih =>
    cases w with
    | nil => rw [array_wrong (by simp),array_wrong (by simp)]; exact fun _ _ => rfl
    | cons t w =>
      rw [array_next,array_next]
      rcases lt_trichotomy t 0 with ht|rfl|ht
      · rw [trim_next_neg _ ht,zero_array]
        exact fun _ h => (hv.below ht w _ h true).symm
      · rw [trim_center]; exact ih hv.next w
      rw [trim_next_pos _ ht]; exact fun _ _ => rfl
theorem Legal.trim [NormedAddCommGroup Y] [NormedSpace ℂ Y] (hd : D.Legal J) : D.trim.Legal J := by
  induction q with
  | zero => exact hd
  | succ q ih =>
    refine ⟨fun t ht => ?_,fun t => ?_⟩
    · change D.trim.next _ = 0
      by_cases h : t < 0
      · exact trim_next_neg _ h
      have he := hd.unroll.1 t (fun he => ht ⟨he,le_of_not_gt h⟩)
      rcases (le_of_not_gt h).eq_or_lt with rfl|hu
      · rw [trim_center,he,trim_zero]
      rw [trim_next_pos _ hu,he]
    change (D.trim.next t).Legal J
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · rw [trim_next_neg _ ht]; exact legal_zero J
    · rw [trim_center]; exact ih (hd.unroll.2 0)
    rw [trim_next_pos _ ht]; exact hd.unroll.2 _
end Tree
end Hilbert16.Transfer
namespace Hilbert16.Flags.Layout
open Transfer
variable {Y : Type} {n q : ℕ} (D : Tree n Y (q+1)) (i : Fin (n+1))
lemma sideTail_trim (d : ℝ) :
    sideTail i D.trim d = sideTail i D d + ∑ t ∈ (D.support.cut d).filter (fun t => t < 0), sidePiece i D t := by
  unfold sideTail
  rw [Tree.trim_root,show D.trim.support = D.support.upper from rfl,Support.upper_cut]
  have he : (∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), sidePiece i D.trim t) =
      ∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), sidePiece i D t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold sidePiece
    rcases (Finset.mem_filter.mp ht).2.eq_or_lt with rfl | hp
    · rw [Tree.trim_center,Tree.trim_root]
    rw [Tree.trim_next_pos _ hp]
  rw [he,← Finset.sum_filter_add_sum_filter_not (D.support.cut d) (fun t => 0 ≤ t)]
  simp only [not_le,sub_add_eq_sub_sub,sub_add_cancel]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Trim
section -- module Hilbert16.Flags.NearWhole
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {hq : q+1 ≤ n+1} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support}
  {G : β × ℂ → ℂ} {k d : ℕ} {t : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (hm : T.Match ord R w (.step V S H)) (hl : Tree.Legal J (.step V S H))
  (hf : T.NearFits ord (.step V S H) hq) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
  (hg : T.Passable R (top hq) k w G) (h : T.Expands R)
  (hv : Tree.Cleared J (.step V S H) 0)
include hm hl hf hk ho hg h hv
lemma Match.negative_near [Driven drift] (hs : t ∈ S.cut 0) (ht : t < 0) (r : ℝ) :
    Expansion.Estimate (T.flank (top hq) (k+3*(Tree.budget S 0).card+3)) (T.re (top hq))
      (weight (T.Z (top hq)) (-t) * T.eval ord (H t).root) r := by
  have he : ∀ t < 0, (H t).Null J := fun _ ht => hv.below ht
  have hb := hm.near_budget hl hf hk ho he
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    refine ⟨0,?_⟩
    have ht' := he t ht []
    have hq' := (T.flank_le 0 (k+3*(Tree.budget S 0).card+3)).trans (T.later (Nat.zero_le _))
    filter_upwards [ho.mem.filter_mono hq'] with x hx
    have hz : T.eval ord (H t).root x = 0 := by
      cases he : H t with
      | pair F => rw [he] at ht'; exact ht' _ (hk hx) (Tree.sign (T.point ord x))
    simp [hz,Real.exp_nonneg]
  rw [← hm.child]
  have ht' : t ∈ Tree.budget S 0 :=
    Finset.mem_insert_of_mem (Support.mem_cut.mpr ⟨(Support.mem_cut.mp hs).1,ht.le.trans (le_add_of_nonneg_right zero_le_one)⟩)
  exact hg.flank_arbitrary hb h hi ht' ht r
omit hv in
lemma Match.center_near [Driven drift] (hv : Tree.First J (.step V S H) 0 0 d) :
    Tendsto (T.eval ord (H 0).root) (T.flank (top hq) (k+d)) (𝓝 0) := by
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    have he := hv.at_order
    rw [Exponent.toList_succ,Tree.array_next] at he
    change (H 0).array [] = 0 at he
    obtain ⟨d',hh⟩ := hv.cleared.next.first
    change Tree.First J (H 0) 0 ((H 0).array []) d' at hh
    rw [he] at hh
    have hb := hh.terminal.1
    refine tendsto_const_nhds.congr' ?_
    have hq' := (T.flank_le 0 (k+d)).trans (T.later (Nat.zero_le _))
    exact (ho.mem.filter_mono hq').mono fun x hx => (hb (T.point ord x) (hk hx)).symm
  have ha : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have he := hm.near_leaf (μ := 0) hl hf hk ho ha hv (fun _ => rfl)
  have ht := he.flank_child hg h hi
  simpa only [factors_null,Pi.zero_apply,one_mul,hm.child] using ht
end Hilbert16.Flags.Layout.Moving
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} (ord : β × ℂ → Y) (D : Tree n Y (q+1)) (hq : q+1 ≤ n+1)
variable {T ord D hq} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {G : β × ℂ → ℂ} {k d : ℕ}
theorem Match.near_whole [Driven drift] (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hg : T.Passable R (top hq) k w G) (h : T.Expands R)
    (hv : Tree.First J D 0 0 d) (hs : T.SideLimit ord D hq)
    (he : G =ᶠ[T.flank (top hq) k] T.eval ord D.root) :
    Tendsto G (T.points (k+d+3*(Tree.budget D.support 0).card+3) (T.zone (top hq))) (𝓝 0) := by
  cases D with
  | step V S H =>
    let i := top hq
    let a := k+d+3*(Tree.budget S 0).card+3
    have h₁ : k+d ≤ a := by unfold a; omega
    have h₂ : k+3*(Tree.budget S 0).card+3 ≤ a := by unfold a; omega
    have hrow : ∀ s ∈ S.cut 0,
        Tendsto (weight (T.Z i) (-s) * T.eval ord (H s).root) (T.flank i a) (𝓝 0) := by
      intro s hs
      rcases (Support.mem_cut.mp hs).2.eq_or_lt with rfl|ht
      · have hz : weight (T.Z i) (-0) = 1 := by funext x; simp [weight]
        rw [hz,one_mul]
        exact (hm.center_near hl hf hk ho hg h hv).mono_left (T.flank_later _ h₁)
      have hu := hm.negative_near hl hf hk ho hg h hv.cleared hs ht 1
      have hd : Decays _ _ _ := ⟨1,one_pos,hu⟩
      exact (hd.tendsto ((T.re_large i _).mono_left (T.flank_le _ _))).mono_left (T.flank_later _ h₂)
    have ht : Tendsto (T.partialSum ord i (S.cut 0) H) (T.flank i a) (𝓝 0) := by
      have he := tendsto_finsetSum (S.cut 0) hrow
      rw [Finset.sum_const_zero] at he
      exact he.congr' (.of_forall fun x => (Finset.sum_apply ..).symm)
    have hside : Tendsto G (T.flank i a) (𝓝 0) := by
      have hu := (hs.mono_left (T.flank_later _ (Nat.zero_le a))).add ht
      rw [zero_add] at hu
      refine hu.congr' ?_
      filter_upwards [he.filter_mono (T.flank_later i (show k ≤ a by omega))] with x hx
      exact (sub_add_cancel _ _).trans hx.symm
    have ha : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
      fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
    have hh := hm.near_leaf (μ := 0) hl hf hk ho ha hv (fun _ => rfl)
    refine tendsto_def.mpr fun s hs => T.flank_join (hside.eventually hs) fun δ hd => ?_
    have hu := hh.fixed_margin h hg hd
    rw [factors_null,one_mul] at hu
    exact (hu.mono_left (T.later h₁)).eventually hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.NearWhole
section -- module Hilbert16.Flags.Discarded
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
variable {Y : Type} {n : ℕ}
public def trimCost : {q : ℕ} → Tree n Y q → ℕ
  | 0,_ => 0
  | _+1,D => 3*(budget D.support 0).card+3+trimCost (D.next 0)
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}
public def Discarded (ord : β × ℂ → Y) (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ t ∈ D.support.set, t < 0 → ∀ r,
      Expansion.Estimate (T.flank (top h) k) (T.re (top h)) (T.piece ord (top h) D t) r ∧
      Expansion.Estimate (T.narrow (top h) k) (T.re (top h)) (T.piece ord (top h) D t) r) ∧
    Discarded ord k (D.next 0) ((Nat.le_succ _).trans h)
variable {T}
lemma Discarded.later (hd : T.Discarded ord k D h) (hk : k ≤ d) : T.Discarded ord d D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    obtain ⟨⟨C,hC⟩,⟨K,hK⟩⟩ := hd.1 t ht hu r
    exact ⟨⟨C,hC.filter_mono (T.flank_later _ hk)⟩,K,hK.filter_mono (T.narrow_later _ hk)⟩
lemma Discarded.shift (hd : (T.delay d).Discarded ord k D h) : T.Discarded ord (d+k) D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    have hh := hd.1 t ht hu r
    rw [T.delay_flank,T.narrow_delay] at hh
    exact hh
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {G : β × ℂ → ℂ} {hq : q+1 ≤ n+1}
theorem Match.discarded [Driven drift] {D : Tree n Y (q+1)}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq) (hc : D.Cleared J 0)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hg : T.Passable R (top hq) k w G) (he : T.Expands R) :
    T.Discarded ord (k+D.trimCost) D hq := by
  induction q using Nat.strong_induction_on generalizing k G w with
  | h q ih =>
    cases D with
    | step V S H =>
      let i := top hq
      let I := Tree.budget S 0
      let a := k+3*I.card+3
      let b := k+(Tree.step V S H).trimCost
      have hb : b = a+(H 0).trimCost := by
        change k+(3*I.card+3+(H 0).trimCost) = (k+3*I.card+3)+(H 0).trimCost
        omega
      have ha : a ≤ b := by omega
      have ht := hm.near_budget hl hf hk ho (t := 0) (fun _ ht => hc.below ht)
      refine ⟨fun t hs hu r => ?_,?_⟩
      · have hu' : t ∈ S.cut 0 := Support.mem_cut.mpr ⟨hs,hu.le⟩
        have hj : t ∈ I := Finset.mem_insert_of_mem (Support.mem_cut.mpr ⟨hs,hu.le.trans (by norm_num)⟩)
        obtain ⟨C,hC⟩ := hm.negative_near hl hf hk ho hg he hc hu' hu r
        refine ⟨⟨C,hC.filter_mono (T.flank_later _ ha)⟩,?_⟩
        have hw := hg.collar_arbitrary ht he hj hu (max r t+1) ((le_max_right r t).trans_lt (lt_add_one _))
        rw [hm.child] at hw
        obtain ⟨K,hK⟩ := T.narrow_estimate ((le_max_left r t).trans_lt (lt_add_one _)) hw
        exact ⟨K,hK.filter_mono (T.narrow_later _ ha)⟩
      cases q with
      | zero => trivial
      | succ q =>
        have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
        obtain ⟨ε,hε⟩ := (hg.advance_eventually hi ht he).exists
        have hu := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hε
        exact hu.later (show k+3*I.card+1+(H 0).trimCost ≤ b by unfold a at hb; omega)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Discarded
section -- module Hilbert16.Flags.TrimFits
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}
namespace Moving
lemma eval_sidePiece (T : L.Moving m A B U p drift) (D : Tree n Y (q+1)) (i : Fin (n+1)) (r : ℝ) :
    T.eval ord (sidePiece i D r) = T.piece ord i D r := rfl
lemma sideError_trim (T : L.Moving m A B U p drift) (D : Tree n Y (q+1)) (hq : q+1 ≤ n+1) (r : ℝ) :
    T.sideError ord D.trim hq r = T.sideError ord D hq r +
      ∑ t ∈ (D.support.cut r).filter (fun t => t < 0), T.piece ord (top hq) D t := by
  rw [← T.sideTail_eq,sideTail_trim]
  change T.eval ord (sideTail (top hq) D r) + T.eval ord
    (∑ t ∈ (D.support.cut r).filter (fun t => t < 0),sidePiece (top hq) D t) = _
  rw [T.sideTail_eq,T.eval_sum]
  rfl
theorem NearFits.trim [m.NeBot] (hf : (T.delay k).NearFits ord D h) (hd : T.Discarded ord k D h) :
    (T.delay k).NearFits ord D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hf.1,fun t => ?_,fun r => ?_⟩
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Tree.trim_next_neg _ ht]; exact ((T.delay k).fits_zero _ _).near
      · rw [Tree.trim_center]; exact ih (hf.2.1 _) hd.2
      rw [Tree.trim_next_pos _ ht]; exact hf.2.1 _
    rw [sideError_trim]
    refine (hf.2.2 r).add (Expansion.Estimate.sum fun t ht => ?_)
    obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ht
    rw [T.narrow_delay,add_zero]
    exact (hd.1 t (Support.mem_cut.mp ht).1 hs r).2
end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
public def DiscardAll (L : Layout f l n) (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.Discarded ord k D h
lemma NearAll.discards {D : Tree n Y (n+1)} (hf : L.NearAll k A bg J D le_rfl)
    (hl : D.Legal J) (hc : D.Cleared J 0) : L.DiscardAll (k+D.trimCost) A bg J D le_rfl := by
  intro β m _ B U p T ord K hi
  let U := T.delay k
  let R := U.bands ord J D
  have hm := U.match_bands D J ord
  have hg : U.Passable R (Fin.last n) 0 [] (U.eval ord D.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,(hf T hi).1.whole,?_⟩
    rw [hm.root]
    exact Eventually.of_forall fun _ _ _ _ => rfl
  have hh := hm.discarded hl (hf T hi) hc hi.subset (hi.delay k).band hg (hf.expands hl (hi.delay k))
  rw [zero_add] at hh
  exact hh.shift
theorem NearTree.trim {D : Tree n Y (n+1)} (hf : L.NearTree bg J D le_rfl) (hc : D.Cleared J 0) :
    L.NearTree bg J D.trim le_rfl := by
  obtain ⟨k,hk⟩ := hf.fits
  refine ⟨hf.legal.trim,k+D.trimCost,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact (ha.later (Nat.le_add_right k _) T hi).trim (ha.discards hf.legal hc T hi)
lemma SideTree.trim_of_discarded (hf : L.SideTree bg J D h) (hd : ∀ᶠ A in atTop, L.DiscardAll k A bg J D h) :
    L.SideTree bg J D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hK => SideFit.make fun r => ?_,fun t => ?_⟩
    · rw [sideTail_trim]
      refine ((hf.1 _ hk hK).transition r).add (Expansion.Estimate.sum fun t ht => ?_)
      obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ht
      refine ⟨0,k,?_⟩
      filter_upwards [hd] with A ha β m _ B U p T ord W hi
      have hu := ((ha T (hi.mono hk)).1 t (Support.mem_cut.mp ht).1 hs (r+1)).1
      have hv := hu.absorb ((T.re_large _ _).mono_left (T.flank_le _ _)) (lt_add_one r)
      filter_upwards [hv] with x hx
      change ‖T.piece ord (top h) D t x‖ ≤ Real.exp (0-r*T.re (top h) x)
      rwa [zero_sub,← neg_mul]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Tree.trim_next_neg _ ht]; exact zero _ _ _ _
    · rw [Tree.trim_center]
      refine ih (hf.2 0) ?_
      filter_upwards [hd] with A ha β m _ B U p T ord K hi
      exact (ha T hi).2
    rw [Tree.trim_next_pos _ ht]; exact hf.2 _
theorem SideTree.trim {D : Tree n Y (n+1)} (hs : L.SideTree bg J D le_rfl)
    (hf : L.NearTree bg J D le_rfl) (hc : D.Cleared J 0) : L.SideTree bg J D.trim le_rfl := by
  obtain ⟨k,hk⟩ := hf.fits
  exact hs.trim_of_discarded (hk.mono fun _ h => h.discards hf.legal hc)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TrimFits
section -- module Hilbert16.Flags.NearArithmetic
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift} {ord : β × ℂ → Y}
  {D E : Tree n Y q} {h : q ≤ n+1} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
namespace Moving
variable [m.NeBot] {hq : q+1 ≤ n+1}
theorem NearFits.sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (hl : ∀ i ∈ s, (D i).Legal J) (hf : ∀ i ∈ s, T.NearFits ord (D i) h) :
    T.NearFits ord (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih (fun i hi => (hl i hi).unroll.2 t) (fun i hi => (hf i hi).2.1 t),fun d => ?_⟩
    · rw [Tree.sum_root,T.eval_sum]
      exact NearRow.sum fun i hi => (hf i hi).1
    rw [T.sideError_sum h d _ hl]
    exact Expansion.Estimate.sum fun i hi => (hf i hi).2.2 d
public def NearCut (T : L.Moving m A B U p drift) (ord : β × ℂ → Y) (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) :=
  Support.Transitions (T.narrow (top h) 0) (T.re (top h)) (T.eval ord D.root) D.support (T.piece ord (top h) D)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma NearCut.product {D E : Tree n Y (q+1)} (hd : T.NearCut ord D hq) (he : T.NearCut ord E hq) :
    T.NearCut ord (D.product E) hq := by
  have hv := (T.narrow_large (top hq) 0).eventually_ge_atTop 0
  intro d
  change Expansion.Estimate _ _ (T.sideError ord (D.product E) hq d) _
  rw [sideError,T.product_partial,Tree.product_root]
  exact Support.Transitions.product hd he (Support.Transitions.orders hd hv) (Support.Transitions.orders he hv) hv d
theorem NearFits.product (hd : T.NearFits ord D h) (he : T.NearFits ord E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.NearFits ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hd.1.mul he.1,fun t => ?_,NearCut.product hd.2.2 he.2.2⟩
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2.1 _) (he.2.1 _) (hv.unroll.2 _) (hw.unroll.2 _))
theorem NearFits.plus (hd : T.NearFits ord D h) (he : T.NearFits ord E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.NearFits ord (D.plus E) h := by
  unfold Tree.plus
  apply sum (J := J) <;> intro t _ <;> cases t <;> assumption
end Moving
variable {bg : Fin (n+1) → Y → ℂ}
lemma NearTree.restrict (hD : L.NearTree bg J D h) {K : Set Y} (hk : K ⊆ J) : L.NearTree bg K D h := by
  obtain ⟨d,hd⟩ := hD.fits
  refine ⟨hD.legal.restrict hk,d,?_⟩
  filter_upwards [hd] with A ha β m _ B U p T ord W hi
  exact ha T (hi.mono hk)
theorem NearTree.product (hd : L.NearTree bg J D h) (he : L.NearTree bg J E h) : L.NearTree bg J (D.product E) h := by
  obtain ⟨k,hk⟩ := hd.fits
  obtain ⟨d,hd'⟩ := he.fits
  refine ⟨hd.legal.product he.legal,max k d,?_⟩
  filter_upwards [hk,hd'] with A hk hh β m _ B U p T ord K hi
  exact (hk.later (le_max_left k d) T hi).product (hh.later (le_max_right k d) T hi) hd.legal he.legal
theorem NearTree.plus (hd : L.NearTree bg J D h) (he : L.NearTree bg J E h) : L.NearTree bg J (D.plus E) h := by
  obtain ⟨k,hk⟩ := hd.fits
  obtain ⟨d,hd'⟩ := he.fits
  refine ⟨Tree.legal_sum _ (by intro i _; cases i <;> first | exact hd.legal | exact he.legal),max k d,?_⟩
  filter_upwards [hk,hd'] with A hk hh β m _ B U p T ord K hi
  exact (hk.later (le_max_left k d) T hi).plus (hh.later (le_max_right k d) T hi) hd.legal he.legal
lemma NearTree.eraseAt (hd : L.NearTree bg J D h) (e : Exponent q) : L.NearTree bg J (D.eraseAt h e) h :=
  hd.plus (certified_atom _ _ (fun _ hx => (hd.legal.analytic_array _ _ hx).neg)).near
lemma SideTree.eraseAt (hd : L.SideTree bg J D h) (hl : D.Legal J) (e : Exponent q) :
    L.SideTree bg J (D.eraseAt h e) h := by
  have ha : AnalyticOnNhd ℂ (-(D.array e.toList)) J := fun _ hx => (hl.analytic_array _ _ hx).neg
  exact hd.plus (SideTree.atom _ _ _ _ _ ha.continuousOn) hl (Tree.legal_atom _ _ ha)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.NearArithmetic
section -- module Hilbert16.Flags.Boundary
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}
namespace Moving
public def Boundary (T : L.Moving m A B U p drift) (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.SideLimit ord D h ∧ Boundary T ord (D.next 0) ((Nat.le_succ _).trans h)
lemma SideLimit.delay {D : Tree n Y (q+1)} {h : q+1 ≤ n+1} (hh : T.SideLimit ord D h) (k : ℕ) :
    (T.delay k).SideLimit ord D h := by
  rw [SideLimit,T.delay_flank,add_zero]
  exact hh.mono_left (T.flank_later _ (Nat.zero_le k))
lemma Boundary.delay (hh : T.Boundary ord D h) (k : ℕ) : (T.delay k).Boundary ord D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.delay k,ih hh.2⟩
lemma Boundary.later (hh : (T.delay k).Boundary ord D h) (hd : k ≤ d) : (T.delay d).Boundary ord D h := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [← T.delay_delay]
  exact hh.delay _
end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
theorem SideTree.boundary (hs : L.SideTree bg J D h) (hc : IsCompact J) :
    ∃ k, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).Boundary ord D h := by
  induction q with
  | zero => exact ⟨0,.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  | succ q ih =>
    obtain ⟨k,hk⟩ := SideFit.limits (hq := h) (hs.1 J Subset.rfl hc)
    obtain ⟨d,hd⟩ := ih (hs.2 0)
    refine ⟨k+d,?_⟩
    filter_upwards [hk,hd] with A hk hd β m _ B U p T ord K hi
    refine ⟨?_,(hd T hi).later (Nat.le_add_left _ _)⟩
    rw [← T.delay_delay]
    exact (hk T hi).delay _
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Boundary
section -- module Hilbert16.Flags.ActiveNull
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q : ℕ} {J : Set Y} {D : Tree n Y q}
lemma Cleared.first_cost (hh : D.Cleared J 0) : ∃ d ≤ D.trimCost, First J D 0 D.centerValue d := by
  induction D with
  | pair g => exact ⟨0,le_rfl,.pair _ hh.agrees⟩
  | step V S H ih =>
    obtain ⟨d,hd,he⟩ := ih 0 hh.next
    refine ⟨3*(budget S 0).card+1+d,?_,?_⟩
    · change _ ≤ 3*(budget S 0).card+3+(H 0).trimCost; omega
    rw [← Exponent.cons_zero]
    exact .step (fun _ ht => hh.below ht) he
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) {i : Fin (n+1)} {ε : ℝ}
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1} {G F : β × ℂ → ℂ}
public def ActiveNull (ord : β × ℂ → Y) (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (T.eval ord D.root) (T.points k (T.active (top h) δ)) (𝓝 0)) ∧
    ActiveNull ord k (D.next 0) ((Nat.le_succ _).trans h)
public def ActiveSame (i : Fin (n+1)) (k : ℕ) (G F : β × ℂ → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), G =ᶠ[T.points k (T.active i δ)] F
lemma patch_active (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (k : ℕ) :
    T.ActiveSame (prev i) k (T.patch i ε G F) F := by
  filter_upwards [TestPath.small_parameters he.1] with δ hd
  filter_upwards [T.here _ _] with x hx
  have hu : x.2 ∉ T.core i ε x.1 := fun hh => hx.1.2 _ (prev_lt hi)
    ((T.D x.1).core_antitone he ⟨hd.1,hd.2.trans he.2⟩ hd.2 hh)
  exact T.patch_outer ((T.D x.1).blend_zero he hu).eq_of_nhds
variable {T}
lemma ActiveSame.flank (hh : T.ActiveSame i k G F) : G =ᶠ[T.flank i k] F := by
  obtain ⟨δ,hd,he⟩ := (tiny.and hh).exists
  exact he.filter_mono (T.flank_active i k hd)
lemma ActiveNull.later (hh : T.ActiveNull ord k D h) (hk : k ≤ d) : T.ActiveNull ord d D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.mono (fun _ ht => ht.mono_left (T.later hk)),ih hh.2⟩
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {hq : q+1 ≤ n+1}
theorem Match.active_null [Driven drift] {D : Tree n Y (q+1)}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq) (hc : D.Cleared J 0)
    (hz : D.centerValue = 0) (hs : T.Boundary ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hg : T.Passable R (top hq) k w G) (he : T.Expands R)
    (hu : T.ActiveSame (top hq) k G (T.eval ord D.root)) :
    T.ActiveNull ord (k+2*D.trimCost) D hq := by
  induction q using Nat.strong_induction_on generalizing k G w with
  | h q ih =>
    obtain ⟨b,hb,hv⟩ := hc.first_cost
    rw [hz] at hv
    have hr := hm.near_whole hl hf hk ho hg he hv hs.1 hu.flank
    have ha : k+b+3*(Tree.budget D.support 0).card+3 ≤ k+2*D.trimCost := by
      have hh : 3*(Tree.budget D.support 0).card+3 ≤ D.trimCost := Nat.le_add_right _ _
      omega
    refine ⟨?_,?_⟩
    · filter_upwards [hu] with δ hu
      exact (hr.mono_left ((T.active_zone _ δ _).trans (T.later ha))).congr' (hu.filter_mono (T.later (by omega)))
    cases q with
    | zero => trivial
    | succ q =>
      have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
      cases D with
      | step V S H =>
        have ht := hm.near_budget hl hf hk ho (t := 0) (fun _ ht => hc.below ht)
        obtain ⟨ε,hε,hp⟩ := (tiny.and (hg.advance_eventually hi ht he)).exists
        have hu := T.patch_active (G := Expansion.weight (T.Z (top hq)) 0 * G)
          (F := Moving.child R w 0) hi hε (k+3*(Tree.budget S 0).card+1)
        conv at hu => rhs; rw [hm.child]
        have hh := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hz hs.2 hp hu
        refine hh.later ?_
        change k+3*(Tree.budget S 0).card+1+2*(H 0).trimCost ≤ k+2*(3*(Tree.budget S 0).card+3+(H 0).trimCost)
        omega
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.ActiveNull
section -- module Hilbert16.Flags.ActiveLimit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q : ℕ}
lemma erase_zero_root (D : Tree n Y q) (h : q ≤ n+1) :
    (D.eraseAt h 0).root = D.root - D.centerValue ∘ Prod.snd := by
  rw [eraseAt,plus_root,atom_root,center_array]
  funext x
  simp [atomFn,sub_eq_add_neg]
lemma plus_next (D E : Tree n Y (q+1)) (t : ℝ) : (D.plus E).next t = (D.next t).plus (E.next t) := by
  change sum Finset.univ (fun i : Bool => (if i then D else E).next t) = _
  unfold plus
  congr 1
  funext i
  cases i <;> rfl
lemma erase_zero_next (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) :
    (D.eraseAt h 0).next 0 = (D.next 0).eraseAt ((Nat.le_succ _).trans h) 0 := by
  rw [eraseAt,plus_next,atom_next,if_pos (show 0 = Exponent.head (0 : Exponent (q+1)) from rfl),← center_array,eraseAt,← center_array]
  rfl
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}
namespace Moving
public def ActiveLimit (ord : β × ℂ → Y) (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (T.eval ord D.root - D.centerValue ∘ ord)
      (T.points k (T.active (top h) δ)) (𝓝 0)) ∧ ActiveLimit ord k (D.next 0) ((Nat.le_succ _).trans h)
variable {T}
lemma ActiveNull.center (hn : T.ActiveNull ord k (D.eraseAt h 0) h) : T.ActiveLimit ord k D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨h₁,h₂⟩ := hn
    rw [Tree.erase_zero_root] at h₁
    rw [Tree.erase_zero_next] at h₂
    exact ⟨h₁,ih h₂⟩
lemma ActiveLimit.later (hl : T.ActiveLimit ord k D h) (hk : k ≤ d) : T.ActiveLimit ord d D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hl.1.mono (fun _ ht => ht.mono_left (T.later hk)),ih hl.2⟩
lemma activeLimit_delay : (T.delay d).ActiveLimit ord k D h ↔ T.ActiveLimit ord (d+k) D h := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [ActiveLimit,ih,T.delay_points]
    rfl
lemma ActiveLimit.trim (hl : T.ActiveLimit ord k D h) : T.ActiveLimit ord k D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [ActiveLimit,Tree.trim_root,Tree.trim_centerValue,Tree.trim_center]
    exact ⟨hl.1,ih hl.2⟩
lemma ActiveLimit.whole {D : Tree n Y (n+1)} (h : T.ActiveLimit ord k D le_rfl) :
    Tendsto (T.eval ord D.root - D.centerValue ∘ ord) (T.points k (T.zone (Fin.last n))) (𝓝 0) := by
  obtain ⟨δ,hδ⟩ := h.1.exists
  rw [← T.active_last δ]
  exact hδ
end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
public def LimitAll (L : Layout f l n) (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.ActiveLimit ord k D h
theorem NearTree.recovery {D : Tree n Y (n+1)} (hd : L.NearTree bg J D le_rfl)
    (hs : L.SideTree bg J D le_rfl) (hv : D.Cleared J 0) (hc : IsCompact J) :
    ∃ k, ∀ᶠ A in atTop, L.LimitAll k A bg J D le_rfl := by
  let E := D.eraseAt le_rfl 0
  have hE := hd.eraseAt 0
  obtain ⟨a,ha⟩ := hE.fits
  obtain ⟨b,hb⟩ := (hs.eraseAt hd.legal 0).boundary hc
  let d := max a b
  refine ⟨d+2*E.trimCost,?_⟩
  filter_upwards [ha,hb] with A ha hb β m _ B U p T ord K hi
  let U := T.delay d
  let R := U.bands ord J E
  have hf := ha.later (le_max_left a b) T hi
  have hm := U.match_bands E J ord
  have hg : U.Passable R (Fin.last n) 0 [] (U.eval ord E.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,hf.1.whole,?_⟩
    rw [hm.root]
    exact Eventually.of_forall fun _ _ _ _ => rfl
  have hz : E.centerValue = 0 := by rw [Tree.center_array]; exact Tree.eraseAt_coeff _
  have hu := hm.active_null hE.legal hf (hv.erase le_rfl) hz ((hb T hi).later (le_max_right a b))
    hi.subset (hi.delay d).band hg (ha.expands hE.legal (hi.delay d)) (Eventually.of_forall fun _ => .rfl)
  rw [zero_add] at hu
  exact Moving.activeLimit_delay.mp hu.center
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ActiveLimit
section -- module Hilbert16.Flags.ActiveFeed
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {β Y I : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {k d : ℕ} {D : I → Tree n Y q} {h : q ≤ n+1}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] {S V : Set (I → ℂ)} {J K : Set Y}
namespace Moving
public def ActiveFeed (T : L.Moving m A B U p drift) (ord : β × ℂ → Y) (S : Set (I → ℂ)) :
    {q : ℕ} → (I → Tree n Y q) → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∃ V ⊆ S, IsCompact V ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in T.points 0 (T.active (top h) δ),
      Tree.feed D (T.point ord x) ∈ V) ∧ ActiveFeed T ord S (Tree.centers D) ((Nat.le_succ _).trans h)
omit [Fintype I] in
lemma center_tendsto {W : Tree n Y q} (hl : W.Legal J) {u : Filter (β × ℂ)} {y : Y}
    (hy : y ∈ J) (ho : Tendsto ord u (𝓝 y)) (hr : Tendsto (T.eval ord W.root - W.centerValue ∘ ord) u (𝓝 0)) :
    Tendsto (T.eval ord W.root) u (𝓝 (W.centerValue y)) := by
  have ha : ContinuousAt W.centerValue y := by rw [Tree.center_array]; exact (hl.analytic_array _ _ hy).continuousAt
  simpa only [zero_add,Pi.sub_apply,sub_add_cancel] using hr.add (ha.tendsto.comp ho)
variable [m.NeBot]
lemma active_image {D : I → Tree n Y (q+1)} {h : q+1 ≤ n+1} (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ i, (D i).Legal J) (hc : ∀ i, T.ActiveLimit ord k (D i) h) (ht : Tree.tipFeed D '' K ⊆ interior V) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in T.points k (T.active (top h) δ), Tree.feed D (T.point ord x) ∈ V := by
  filter_upwards [eventually_all.mpr (fun i => (hc i).1)] with δ hr
  have hm := ((ho.higher (Fin.zero_le (top h))).mem.filter_mono ((T.active_zone _ δ k).trans (T.later (Nat.zero_le k))))
  refine eventually_compact ho.compact hm fun u hu y hy ht' => ?_
  have he : Tendsto (fun x => Tree.feed D (T.point ord x)) u (𝓝 (Tree.tipFeed D y)) := by
    rw [Tree.center_feed]
    exact tendsto_pi_nhds.mpr fun i => center_tendsto (hl i) (hk hy) ht' ((hr i).mono_left hu)
  exact he.eventually (mem_interior_iff_mem_nhds.mp (ht (mem_image_of_mem _ hy)))
theorem active_feed (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hl : ∀ i, (D i).Legal J)
    (hc : ∀ i, T.ActiveLimit ord 0 (D i) h) (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) :
    T.ActiveFeed ord S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih (fun i => (hl i).unroll.2 0) (fun i => (hc i).2) ht⟩
    obtain ⟨V,hV,hK,hv⟩ := exists_compact_between
      (ho.compact.image_of_continuousOn ((Tree.analytic_tipFeed D hl).continuousOn.mono hk)) hs
      (image_subset_iff.mpr fun _ hy => ht (hk hy))
    exact ⟨V,hv,hV,active_image hk ho hl hc hK⟩
lemma ActiveFeed.child {h : q+1 ≤ n+1} (hc : T.ActiveFeed ord S D ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (ht : MapsTo (Tree.tipFeed D) J S) :
    ∃ V ⊆ S, IsCompact V ∧ ∀ᶠ x in T.narrow (top h) 0, Tree.feed D (T.point ord x) ∈ V := by
  cases q with
  | zero =>
    let g := Tree.tipFeed D
    refine ⟨g '' K,image_subset_iff.mpr (fun _ hy => ht (hk hy)),
      ho.compact.image_of_continuousOn ((Tree.analytic_tipFeed D hl).continuousOn.mono hk),?_⟩
    filter_upwards [ho.mem.filter_mono (T.narrow_zone _ _)] with x hx
    rw [Tree.feed_tip D hcD]
    exact mem_image_of_mem _ hx
  | succ q =>
    obtain ⟨V,hv,hc,he⟩ := hc.1
    obtain ⟨δ,hd,hu⟩ := (tiny.and he).exists
    exact ⟨V,hv,hc,hu.filter_mono (T.narrow_child (top h) 0 hd)⟩
end Moving
variable {bg : Fin (n+1) → Y → ℂ}
theorem active_side_feed (hcD : ∀ i,(D i).Clean) (hl : ∀ i, (D i).Legal J) (hd : ∀ᶠ A in atTop, ∀ i, L.LimitAll k A bg J (D i) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hs : IsOpen S) : L.SideFeed bg J S D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => ?_,ih (fun i => (hcD i).2) (fun i => (hl i).unroll.2 0) ?_ ht⟩
    swap
    · filter_upwards [hd] with A ha i β m _ B U p T ord W hi
      exact (ha i T hi).2
    obtain ⟨V,hV,hK,hv⟩ := exists_compact_between
      (hc.image_of_continuousOn ((Tree.analytic_tipFeed D hl).continuousOn.mono hk)) hs
      (image_subset_iff.mpr fun _ hy => ht (hk hy))
    refine ⟨V,hv,hV,?_⟩
    cases q with
    | zero =>
      filter_upwards [L.side_mem bg K (top h)] with w hw
      rw [Tree.feed_tip (Tree.centers D) (fun i => (hcD i).2)]
      exact interior_subset (hK (mem_image_of_mem _ hw))
    | succ q =>
      refine ⟨k,?_⟩
      filter_upwards [hd] with A ha β m _ B U p T ord W hi
      have hu := Moving.active_image (D := Tree.centers D) (hi.subset.trans hk) hi.band
        (fun i => (hl i).unroll.2 0) (fun i => (ha i T (hi.mono hk)).2) ((image_mono hi.subset).trans hK)
      obtain ⟨δ,he,hh⟩ := (Moving.tiny.and hu).exists
      exact hh.filter_mono (T.flank_child_active (top h) k he)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ActiveFeed
section -- module Hilbert16.Flags.NearWords
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}
  {h : q+1 ≤ n+1} {D E : Tree n Y (q+1)}
public structure NearRows (T : L.Moving m A B U p drift) (J : Set Y) (ord : β × ℂ → Y)
    (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) : Prop where
  legal : D.Legal J
  child : ∀ t, T.NearFits ord (D.next t) ((Nat.le_succ _).trans h)
  cut : ∀ d,
    Expansion.Estimate (T.narrow (top h) 0) (T.re (top h))
      (T.eval ord D.root - T.partialSum ord (top h) (D.support.cut d) D.next) d
lemma NearFits.rows (hf : T.NearFits ord D h) (hl : D.Legal J) : T.NearRows J ord D h := ⟨hl,hf.2.1,hf.2.2⟩
lemma NearRows.fits (hd : T.NearRows J ord D h) (hr : T.NearRow (top h) (T.eval ord D.root)) :
    T.NearFits ord D h := ⟨hr,hd.child,hd.cut⟩
variable [m.NeBot]
lemma child_narrow {C : Tree n Y q} (hc : T.NearFits ord C ((Nat.le_succ _).trans h))
    (hl : C.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0) :
    Expansion.Subexponential (T.narrow (top h) 0) (T.re (top h)) (T.eval ord C.root) := by
  intro a ha
  refine T.narrow_estimate (by linarith : -a < -(a/2)) ?_
  cases q with
  | zero =>
    have hh : T.Fits ord C ((Nat.le_succ _).trans h) := by cases C; trivial
    filter_upwards [tiny] with ε he
    exact (T.child_subexp (hq := h) hh hl hk ho he) _ (half_pos ha)
  | succ q =>
    have hi : top h ≠ 0 := by intro e; have he := congrArg Fin.val e; simp [top] at he
    filter_upwards [NearRow.lower (i := top h) hc.1 hi 0] with ε he
    exact he _ (half_pos ha)
lemma NearRows.product (hd : T.NearRows J ord D h) (he : T.NearRows J ord E h) : T.NearRows J ord (D.product E) h :=
  ⟨hd.legal.product he.legal,fun _ => NearFits.sum _ (fun _ _ => (hd.legal.unroll.2 _).product (he.legal.unroll.2 _))
    (fun _ _ => (hd.child _).product (he.child _) (hd.legal.unroll.2 _) (he.legal.unroll.2 _)),
    NearCut.product hd.cut he.cut⟩
theorem NearRows.collect {I : Type} {Q : I → Tree n Y (q+1)} {V : Point n Y → ℂ}
    (hc : Tree.Local Q) (hd : ∀ u, T.NearRows J ord (Q u) h)
    (he : ∀ d, ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.narrow (top h) 0) (T.re (top h))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (Q u).root) d) :
    T.NearRows J ord (hc.collect V) h where
  legal := hc.legal_collect (fun u => (hd u).legal)
  child t := NearFits.sum _ (fun i _ => (hd i).legal.unroll.2 t) (fun i _ => (hd i).child t)
  cut d := by
    obtain ⟨s,hs,hb⟩ := he d
    change Expansion.Estimate _ _ (T.eval ord V - T.partialSum ord _ (hc.parents.cut d) hc.children) d
    rw [T.partialSum_collect s (D := Q) (fun i _ => hc.cut_subset i d)
      (fun i _ => (hd i).legal.unroll.1) (fun t ht => hc.children_root t s
        ((hc.mono_index (Support.mem_cut.mp ht).2).trans hs) (fun i => (hd i).legal.unroll.1 t))]
    have ht := Expansion.Estimate.sum (s := s) (fun i _ => (hd i).cut d)
    rw [Finset.sum_sub_distrib] at ht
    simpa only [sub_add_sub_cancel] using hb.add ht
theorem NearRows.lift {H : Tree n Y q} (hl : H.Legal J) (hh : T.NearFits ord H ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) : T.NearRows J ord H.lift h where
  legal := hl.lift
  child t := by
    change T.NearFits ord (if t=0 then H else 0) _
    split <;> first | exact hh | exact (T.fits_zero _ _).near
  cut d := by
    rw [partial_lift]
    change Expansion.Estimate _ _ (T.eval ord H.root - _) _
    split
    · rw [sub_self]; exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
    rename_i hd
    rw [sub_zero]
    exact Expansion.Estimate.of_subexponential (child_narrow hh hl hk ho) (lt_of_not_ge hd)
theorem NearRows.increment (hd : T.NearRows J ord D h) (hk : K ⊆ J) (ho : T.OnBand ord K 0) :
    T.NearRows J ord D.increment h where
  legal := hd.legal.increment
  child t := by
    change T.NearFits ord (if t=0 then 0 else D.next t) _
    split <;> first | exact hd.child _ | exact (T.fits_zero _ _).near
  cut d := by
    rw [partial_increment T hd.legal]
    have hh := (hd.cut d).sub ((NearRows.lift (hd.legal.unroll.2 0) (hd.child 0) hk ho).cut d)
    rw [sub_sub_sub_comm] at hh
    exact hh
variable {I : Type}
theorem NearRows.mixed {D : I → Tree n Y (q+1)} {C : Tree n Y q} (hd : ∀ i, T.NearRows J ord (D i) h)
    (hC : C.Legal J) (hc : T.NearFits ord C ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (w : List I) : T.NearRows J ord (Tree.mixed D C w) h := by
  induction w with
  | nil => exact NearRows.lift hC hc hk ho
  | cons i _ ih => exact ((hd i).increment hk ho).product ih
omit [m.NeBot] in
theorem NearRows.gap {C : Tree n Y (q+1)} (hd : T.NearRows J ord C h)
    {a d : ℝ} (ha : a ∈ lowerBounds C.support.set) (hb : d < a) :
    Expansion.Estimate (T.narrow (top h) 0) (T.re (top h)) (T.eval ord C.root) d := by
  have hz : C.support.cut d = ∅ := by
    ext u
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun h => hb.not_ge ((ha h.1).trans h.2)
  simpa [hz,partialSum] using hd.cut d
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.NearWords
section -- module Hilbert16.Flags.NearOperation
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer Generated TrialSegment
variable {α : Type} {β Y I : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I]
  {ord : β × ℂ → Y} {J K : Set Y} {S : Set (I → ℂ)} {h : q ≤ n+1}
  {D : I → Tree n Y q} {F : (I → ℂ) → ℂ}
theorem near_operation (hk : K ⊆ J) (ho : T.OnBand ord K 0)
    (hl : ∀ j, (D j).Legal J) (hd : ∀ j, (D j).Clean) (hf : ∀ j, T.NearFits ord (D j) h)
    (ht : MapsTo (Tree.tipFeed D) J S) (hc : T.ActiveFeed ord S D h) (hF : AnalyticOnNhd ℂ F S) :
    T.NearFits ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    let D₀ := Tree.centers D
    have hl₀ (j) : (D₀ j).Legal J := (hl j).unroll.2 0
    have hd₀ (j) : (D₀ j).Clean := (hd j).2
    have hf₀ (j) : T.NearFits ord (D₀ j) ((Nat.le_succ _).trans h) := (hf j).2.1 0
    let H := fun w => Tree.operation D₀ hd₀ (divided F w)
    let Q := Tree.terms D H
    have hQ : Tree.Local Q := Tree.local_terms D H hd
    have hh (w) : T.NearRows J ord (Q w) h :=
      NearRows.mixed (fun j => (hf j).rows (hl j))
        (Tree.legal_operation D₀ hd₀ _ hl₀ ht (analytic_divided hF w))
        (ih hl₀ hd₀ hf₀ ht hc.2 (analytic_divided hF w)) hk ho w
    let i := top h
    obtain ⟨M,hM,hm,hu⟩ := hc.1
    have hr : T.NearRow i (T.eval ord (F ∘ Tree.feed D)) := by
      filter_upwards [eventually_all.mpr (fun j => (hf j).1),hu] with δ hs ht
      have he := PoleRegular.compose (fun j => (hs j).pole) hm ht (hF.mono hM)
      exact ⟨he.pole,fun _ => he.growth⟩
    change T.NearFits ord (hQ.collect (F ∘ Tree.feed D)) h
    refine (NearRows.collect hQ hh ?_).fits hr
    intro d
    obtain ⟨a,ha,hgap⟩ := Tree.exists_gap D hd
    obtain ⟨N,hN⟩ := exists_nat_gt (d / (a/2/2))
    have hN' : d < N * (a/2/2) := (div_lt_iff₀ (by positivity)).mp hN
    refine ⟨short I N,?_,?_⟩
    · intro w hw
      obtain ⟨t,ht,hd⟩ := (hQ.mem_index d w).mp hw
      exact Tree.terms_short D H hgap ha (hN'.trans_le (by gcongr; linarith)) ht hd
    let b := Tree.feed D₀ ∘ T.point ord
    let z := fun x j => (D j).increment.root (T.point ord x)
    let g := T.narrow i 0
    obtain ⟨V,hv,hc',hb⟩ := ActiveFeed.child (h := h) hc.2 hk ho hd₀ hl₀ ht
    have hv' : Tendsto (T.re i) g atTop := T.narrow_large _ _
    have hz (j) : Expansion.Estimate g (T.re i) (fun x => z x j) (a/2) :=
      (((hf j).rows (hl j)).increment hk ho).gap (hgap j) (half_lt_self ha)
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
end -- module Hilbert16.Flags.NearOperation
section -- module Hilbert16.Flags.ActiveJoint
noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type} {β X Y I : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
namespace Moving
variable (T : L.Moving m A B U p drift) {ord : β × ℂ → Y} {h : q ≤ n+1}
public def ActiveJoint (ord : β × ℂ → Y) (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in T.points 0 (T.active i δ), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)
public def ActiveJointRows (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.ActiveJoint ord (top h) D.root ∧ ∀ t, ActiveJointRows ord (D.next t) ((Nat.le_succ _).trans h)
lemma JointRows.active {T : L.Moving m A B U p drift} {D : Tree n Y q} (hj : T.JointRows ord D h) :
    T.ActiveJointRows ord D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨tiny.mono (fun _ hd => hj.1.filter_mono (T.active_annulus _ _ hd)),fun t => ih (hj.2 t)⟩
lemma ActiveJointRows.delay {T : L.Moving m A B U p drift} {D : Tree n Y q} (hj : T.ActiveJointRows ord D h) (d : ℕ) :
    (T.delay d).ActiveJointRows ord D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨hj.1.mono (fun δ he => he.filter_mono (T.delay_le d 0 (T.active _ δ))),fun t => ih (hj.2 t)⟩
lemma ActiveJointRows.trim {T : L.Moving m A B U p drift} {D : Tree n Y q} (hj : T.ActiveJointRows ord D h) :
    T.ActiveJointRows ord D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hj.1,fun t => ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Tree.trim_next_neg _ ht]; exact (T.joint_zero _).active
    · rw [Tree.trim_center]; exact ih (hj.2 _)
    rw [Tree.trim_next_pos _ ht]; exact hj.2 _
lemma active_joint_sum {P : Type} (s : Finset P) {H : P → Tree n Y q}
    (hg : ∀ j ∈ s, T.ActiveJointRows ord (H j) h) : T.ActiveJointRows ord (Tree.sum s H) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih fun j hj => (hg j hj).2 t⟩
    filter_upwards [(eventually_all_finset s).mpr (fun j hj => (hg j hj).1)] with δ hδ
    filter_upwards [(eventually_all_finset s).mpr hδ] with x hx
    have he : T.loose (Tree.sum s H).root x.1 = fun z => ∑ j ∈ s, T.loose (H j).root x.1 z := by
      funext z
      simp only [Tree.sum_root,loose,Finset.sum_apply]
    rw [he]
    exact ContDiffAt.sum hx
lemma active_joint_product {D E : Tree n Y q} (hf : T.ActiveJointRows ord D h) (hg : T.ActiveJointRows ord E h) :
    T.ActiveJointRows ord (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => T.active_joint_sum _ fun a _ => ih (hf.2 a.1) (hg.2 a.2)⟩
    filter_upwards [hf.1,hg.1] with δ hf hg
    filter_upwards [hf,hg] with x hf hg
    exact hf.mul hg
lemma active_joint_mixed {D : I → Tree n Y (q+1)} {E : Tree n Y q}
    (hf : ∀ j t, T.ActiveJointRows ord ((D j).next t) h) (hg : T.ActiveJointRows ord E h) (w : List I) (t : ℝ) :
    T.ActiveJointRows ord ((Tree.mixed D E w).next t) h := by
  induction w generalizing t with
  | nil =>
    change T.ActiveJointRows ord (if t=0 then E else 0) h
    split
    · exact hg
    exact (T.joint_zero h).active
  | cons i w ih =>
    have hd (s) : T.ActiveJointRows ord ((D i).increment.next s) h := by
      change T.ActiveJointRows ord (if s=0 then 0 else (D i).next s) h
      split
      · exact (T.joint_zero h).active
      exact hf i s
    exact T.active_joint_sum _ fun u _ => T.active_joint_product (hd u.1) (ih u.2)
variable [Fintype I] [DecidableEq I] {S : Set (I → ℂ)} {F : (I → ℂ) → ℂ} {D : I → Tree n Y q}
theorem active_joint_operation (hd : ∀ i, (D i).Clean) (hj : ∀ i, T.ActiveJointRows ord (D i) h)
    (hc : T.ActiveFeed ord S D h) (hf : AnalyticOnNhd ℂ F S) :
    T.ActiveJointRows ord (Tree.operation D hd F) h := by
  induction q generalizing F with
  | zero => trivial
  | succ q ih =>
    constructor
    · obtain ⟨K,hk,_,hv⟩ := hc.1
      filter_upwards [eventually_all.mpr (fun i => (hj i).1),hv] with δ hj hv
      filter_upwards [eventually_all.mpr hj,hv] with x hs hv
      exact ContDiffAt.comp (f := fun u i => T.loose (D i).root x.1 u) (x.2,ord x)
        ((hf _ (hk hv)).restrictScalars (𝕜 := ℝ)).contDiffAt (contDiffAt_pi.mpr hs)
    intro t
    exact T.active_joint_sum _ fun w _ => T.active_joint_mixed (fun j => (hj j).2)
      (ih _ (fun j => (hj j).2 0) hc.2 (analytic_divided hf w)) w t
end Moving
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ActiveJoint
section -- module Hilbert16.Flags.Development
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {k d : ℕ} {D E : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
public structure Moving.Developed (T : L.Moving m A B U p) (ord : β × ℂ → Y) (D : Tree n Y (n+1)) : Prop where
  fits : T.NearFits ord D le_rfl
  joint : T.ActiveJointRows ord D le_rfl
  hol : ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ D.root (T.point ord x)
public def Develops (L : Layout f l n) (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (D : Tree n Y (n+1)) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).Developed ord D
public structure Development (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  legal : D.Legal J
  side : L.SideTree bg J D le_rfl
  tests : ∃ k, ∀ᶠ A in atTop, L.Develops k A bg J D
lemma Moving.Developed.delay (h : T.Developed ord D) (k : ℕ) : (T.delay k).Developed ord D :=
  ⟨h.fits.delay k,h.joint.delay k,h.hol.filter_mono (T.delay_le _ _ _)⟩
lemma Develops.later (h : L.Develops k A bg J D) (hk : k ≤ d) : L.Develops d A bg J D := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  intro β m _ B U p T ord K hi
  rw [← T.delay_delay]
  exact (h T hi).delay _
lemma Develops.near (h : L.Develops k A bg J D) : L.NearAll k A bg J D le_rfl :=
  fun T _ _ hi => (h T hi).fits
lemma Family.development (hd : L.Family bg J D) (hs : L.SideTree bg J D le_rfl) : L.Development bg J D := by
  refine ⟨hd.tree.legal,hs,0,?_⟩
  filter_upwards [hd.tree.fits,hd.joint,hd.outer] with A hf hj ho β m _ B U p T ord K hi
  rw [Moving.delay_zero]
  exact ⟨(hf T hi).near,(hj T hi).active,ho T hi⟩
namespace Development
lemma tree (hd : L.Development bg J D) : L.NearTree bg J D le_rfl := by
  obtain ⟨k,hk⟩ := hd.tests
  exact ⟨hd.legal,k,hk.mono fun _ h => h.near⟩
lemma restrict (hd : L.Development bg J D) (hk : K ⊆ J) : L.Development bg K D := by
  obtain ⟨k,ha⟩ := hd.tests
  refine ⟨hd.legal.restrict hk,hd.side.mono hk,k,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord W hi
  exact ha T (hi.mono hk)
theorem trim (hd : L.Development bg J D) (hv : D.Cleared J 0) : L.Development bg J D.trim := by
  obtain ⟨k,ha⟩ := hd.tests
  refine ⟨hd.legal.trim,hd.side.trim hd.tree hv,k+D.trimCost,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord K hi
  have he := ha.later (Nat.le_add_right k D.trimCost) T hi
  exact ⟨he.fits.trim (NearAll.discards ha.near hd.legal hv T hi),he.joint.trim,he.hol⟩
theorem atom [IsScalarTower ℝ ℂ Y] (e : Exponent (n+1)) {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) :
    L.Development bg J (Tree.atom le_rfl e g) := by
  have hd := certified_atom (L := L) (bg := bg) le_rfl e hg
  refine ⟨hd.legal,SideTree.atom _ _ _ _ _ hg.continuousOn,0,?_⟩
  filter_upwards [hd.fits] with A hf β m _ B U p T ord K hi
  rw [Moving.delay_zero]
  refine ⟨(hf T hi).near,(T.joint_atom _ _ hi.band (hg.mono hi.subset)).active,?_⟩
  filter_upwards [(hi.band.higher (Fin.zero_le (Fin.last n))).mem] with x hx
  exact analytic_atom _ _ (hg _ (hi.subset hx))
theorem product (hd : L.Development bg J D) (he : L.Development bg J E) : L.Development bg J (D.product E) := by
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨d,hv⟩ := he.tests
  refine ⟨hd.legal.product he.legal,hd.side.product he.side hd.legal he.legal,max k d,?_⟩
  filter_upwards [hk,hv] with A ha hb β m _ B U p T ord K hi
  have h₁ := ha.later (le_max_left k d) T hi
  have h₂ := hb.later (le_max_right k d) T hi
  refine ⟨h₁.fits.product h₂.fits hd.legal he.legal,(T.delay _).active_joint_product h₁.joint h₂.joint,?_⟩
  rw [Tree.product_root]
  exact (h₁.hol.and h₂.hol).mono fun _ h => h.1.mul h.2
theorem plus (hd : L.Development bg J D) (he : L.Development bg J E) : L.Development bg J (D.plus E) := by
  obtain ⟨k,hk⟩ := hd.tests
  obtain ⟨d,hv⟩ := he.tests
  refine ⟨(hd.tree.plus he.tree).legal,hd.side.plus he.side hd.legal he.legal,max k d,?_⟩
  filter_upwards [hk,hv] with A ha hb β m _ B U p T ord K hi
  have h₁ := ha.later (le_max_left k d) T hi
  have h₂ := hb.later (le_max_right k d) T hi
  refine ⟨h₁.fits.plus h₂.fits hd.legal he.legal,?_,?_⟩
  · unfold Tree.plus
    exact (T.delay _).active_joint_sum _ (by intro i _; cases i <;> first | exact h₁.joint | exact h₂.joint)
  rw [Tree.plus_root]
  exact (h₁.hol.and h₂.hol).mono fun _ h => h.1.add h.2
end Development
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Development
section -- module Hilbert16.Flags.DevelopOperation
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {I Y : Type} [Fintype I] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : I → Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
lemma common_delay {H : I → ℕ → ℝ → Prop}
    (hm : ∀ i j k A, j ≤ k → H i j A → H i k A) (h : ∀ i, ∃ k, ∀ᶠ A in atTop, H i k A) :
    ∃ k, ∀ᶠ A in atTop, ∀ i, H i k A := by
  choose k hk using h
  refine ⟨Finset.univ.sup k,?_⟩
  filter_upwards [eventually_all.mpr hk] with A ha i
  exact hm _ _ _ _ (Finset.le_sup (Finset.mem_univ i)) (ha i)
omit [NormedSpace ℝ Y] in
lemma LimitAll.later {d k : ℕ} {A : ℝ} {E : Tree n Y (n+1)}
    (h : L.LimitAll k A bg J E le_rfl) (he : k ≤ d) : L.LimitAll d A bg J E le_rfl :=
  fun T _ _ hi => (h T hi).later he
theorem Development.recovers {E : Tree n Y (n+1)} (hd : L.Development bg J E) (he : E.Clean) (hj : IsCompact J) :
    ∃ k, ∀ᶠ A in atTop, L.LimitAll k A bg J E le_rfl := by
  obtain ⟨_,hh⟩ := he.first_zero hd.legal
  exact hd.tree.recovery hd.side hh.cleared hj
theorem Development.operation [DecidableEq I] {F : (I → ℂ) → ℂ} (hd : ∀ i, L.Development bg J (D i))
    (he : ∀ i, (D i).Clean) (hj : IsCompact J) (hf : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed D y)) :
    L.Development bg J (Tree.operation D he F) := by
  let S := {z | AnalyticAt ℂ F z}
  have hS : IsOpen S := isOpen_analyticAt ℂ F
  have ht : MapsTo (Tree.tipFeed D) J S := hf
  have ha : AnalyticOnNhd ℂ F S := fun _ h => h
  have hl := fun i => (hd i).legal
  obtain ⟨d,hs⟩ := common_delay (H := fun i k A => L.LimitAll k A bg J (D i) le_rfl)
    (fun _ _ _ _ hu h => LimitAll.later h hu) (fun i => (hd i).recovers (he i) hj)
  obtain ⟨k,hk⟩ := common_delay (H := fun i k A => L.Develops k A bg J (D i))
    (fun _ _ _ _ hu h => Develops.later h hu) (fun i => (hd i).tests)
  refine ⟨Tree.legal_operation _ _ _ hl ht ha, SideTree.operation hl he (fun i => (hd i).side) ht
    (active_side_feed he hl hs ht hS) ha,max k d,?_⟩
  filter_upwards [hs,hk] with A hs hk β m _ B U p T ord K hi
  let R := T.delay (max k d)
  have hc (i) : R.ActiveLimit ord 0 (D i) le_rfl :=
    Moving.activeLimit_delay.mpr ((hs i T hi).later (le_max_right k d))
  have hv (i) : R.Developed ord (D i) := Develops.later (hk i) (le_max_left k d) T hi
  have hb := (hi.delay (max k d)).band
  have he' := Moving.active_feed hi.subset hb hl hc ht hS
  refine ⟨R.near_operation hi.subset hb hl he (fun i => (hv i).fits) ht he' ha,
    R.active_joint_operation he (fun i => (hv i).joint) he' ha,?_⟩
  obtain ⟨V,hV,_,hδ⟩ := he'.1
  obtain ⟨δ,hδ⟩ := hδ.exists
  change ∀ᶠ x in R.points 0 (R.active (Fin.last n) δ), _ at hδ
  rw [R.active_last] at hδ
  rw [Tree.operation_root]
  filter_upwards [hδ,eventually_all.mpr (fun i => (hv i).hol)] with x hx hn
  exact (ha _ (hV hx)).comp_of_eq (AnalyticAt.pi hn) rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DevelopOperation
section -- module Hilbert16.Flags.DevelopPull
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p} {ord : β × ℂ → X}
  {g : X → Y} {D : Tree n Y q} {h : q ≤ n+1}
lemma Moving.NearFits.mapOrd (hf : T.NearFits (g ∘ ord) D h) : T.NearFits ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨hf.1,fun t => ih t (hf.2.1 t),fun d => ?_⟩
    rw [← T.sideTail_eq,sideTail_mapOrd]
    change Expansion.Estimate _ _ (T.eval (g ∘ ord) (sideTail (top h) (.step V I H) d)) _
    rw [T.sideTail_eq]
    exact hf.2.2 d
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {J W : Set X} {K : Set Y}
lemma Moving.ActiveJointRows.mapOrd [m.NeBot] (hc : T.ActiveJointRows (g ∘ ord) D h)
    (ho : T.OnBand ord W 0) (hg : AnalyticOnNhd ℂ g W) :
    T.ActiveJointRows ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (hc.2 t)⟩
    filter_upwards [hc.1] with δ hc
    filter_upwards [(ho.higher (Fin.zero_le (top h))).mem.filter_mono (T.active_zone _ δ 0),hc] with x hx hc
    have ha : AnalyticAt ℂ (fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) :=
      analyticAt_fst.prod ((hg _ hx).comp_of_eq analyticAt_snd rfl)
    exact ContDiffAt.comp (f := fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) hc ha.restrictScalars.contDiffAt
theorem Development.mapOrd {D : Tree n Y (n+1)} (hd : L.Development bg K D)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    L.Development (fun i => bg i ∘ g) J (Tree.mapOrd g D) := by
  obtain ⟨d,ha⟩ := hd.tests
  refine ⟨hd.legal.mapOrd hg hm,hd.side.mapOrd hg hm,d,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord W hi
  have hu := ha T (hi.compose hg hm)
  have hb := (hi.delay d).band
  refine ⟨hu.fits.mapOrd,hu.joint.mapOrd hb (hg.mono hi.subset),?_⟩
  rw [Tree.mapOrd_root]
  filter_upwards [(hb.higher (Fin.zero_le (Fin.last n))).mem,hu.hol] with x hx hc
  exact hc.comp_of_eq (analyticAt_fst.prod ((hg _ (hi.subset hx)).comp_of_eq analyticAt_snd rfl)) rfl
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {J K : Set Y} {y : Y}
lemma Moving.Inputs.change {β : Type} {m : Filter β} {A B U p : ℝ} {T : L.Moving m A B U p} {ord : β × ℂ → Y}
    (hi : T.Inputs bh J K ord) (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) :
    T.Inputs bg J K ord := by
  refine ⟨hi.subset,hi.band,?_,hi.control⟩
  filter_upwards [hi.background,hi.band.mem] with w hw hm i ht
  exact (he _ (hi.subset hm) i ht).trans (hw i ht)
lemma side_change (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) (i) :
    L.sideFilter bh J i ≤ L.sideFilter bg J i := by
  rintro s ⟨k,hk⟩
  refine ⟨k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact ha T (hi.change he)
lemma SideTree.change {D : Tree n Y q} {h : q ≤ n+1} (hd : L.SideTree bg J D h)
    (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) : L.SideTree bh J D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => SideFit.make fun d => ?_,fun t => ih (hd.2 t)⟩
    obtain ⟨C,hC⟩ := (hd.1 K hk hc).transition d
    exact ⟨C,hC.filter_mono (side_change (fun _ hu => he _ (hk hu)) _)⟩
variable [NormedSpace ℝ Y] {D : Tree n Y (n+1)}
lemma Development.change (hd : L.Development bg J D) (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) :
    L.Development bh J D := by
  obtain ⟨k,hk⟩ := hd.tests
  refine ⟨hd.legal,hd.side.change he,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact ha T (hi.change he)
end Hilbert16.Flags.Layout
namespace Hilbert16.Transfer.Tree
variable {X Y : Type} {n q : ℕ} {J : Set Y} {D : Tree n Y q}
lemma Cleared.trim_clean (h : D.Cleared J 0) {g : X → Y} (hg : ∀ x,g x ∈ J) :
    (D.trim.mapOrd g).Clean := by
  induction q with
  | zero =>
    cases D
    exact funext fun x => h.agrees (hg x)
  | succ q ih =>
    constructor
    · exact fun _ ht => ht.2
    change (D.trim.next 0 |>.mapOrd g).Clean
    rw [trim_center]
    exact ih h.next
end Hilbert16.Transfer.Tree
end
end -- module Hilbert16.Flags.DevelopPull
section -- module Hilbert16.Flags.ActiveAverage
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p δ : ℝ} (T : L.Moving m A B U p) {i : Fin (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
public def JointWithin (ord : β × ℂ → Y) (i : Fin (n+1)) (δ : ℝ) (V : Point n Y → ℂ) :=
  ∀ᶠ x in T.points 0 (T.active i δ), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)
variable [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}
omit [CompactSpace S] in
lemma active_joint_wide (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    ∀ᶠ x in T.points 0 (T.active i δ), ∀ t ∈ S, ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x,t) :=
  (T.every_wide S (O := T.active i δ)).mp hv
lemma active_joint_mean (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    T.JointWithin ord i δ (Tree.meanRow M V) := by
  filter_upwards [T.active_joint_wide hv] with x hx
  let f : (ℂ × Y) × X → ℂ := fun w => T.loose V x.1 (w.1.1,w.1.2,w.2)
  have hf (t) (ht : t ∈ S) : ContDiffAt ℝ 1 f ((x.2,ord x),t) :=
    ContDiffAt.comp (f := fun w : (ℂ × Y) × X => (w.1.1,w.1.2,w.2)) ((x.2,ord x),t) (hx t ht)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  exact smooth_mean M hf
omit [CompactSpace S] in
lemma active_packaged_joint (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    ∀ᶠ x in T.points 0 (T.active i δ), ∀ t : S,
      T.packaged S ord V x t = (T.wide S).eval (pairOrd ord) V (pack x t.val) := by
  filter_upwards [T.active_joint_wide hv] with x hx t
  exact ODE.substitute_apply (fun u : S =>
    (hx _ u.property).continuousAt.comp_of_eq (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)) rfl) t
lemma active_mean_growth (hv : (T.wide S).JointWithin (pairOrd ord) i δ V)
    (hg : (T.wide S).Growth i 0 ((T.wide S).active i δ) ((T.wide S).eval (pairOrd ord) V)) :
    T.Growth i 0 (T.active i δ) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨H,hH,K,hK,he⟩ := hg
  refine ⟨H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.active_packaged_joint hv,(T.every_wide S (O := T.active i δ)).mp he] with x hx he
  rw [eval_mean,show H*(T.Z i x).re+(K+‖M‖)=‖M‖+(H*(T.Z i x).re+K) by ring,Real.exp_add]
  exact mean_norm M (Real.exp_pos _).le fun t => by rw [hx]; exact he _ t.property
lemma active_mean_pole_growth [Nonempty S] (hv : (T.wide S).JointWithin (pairOrd ord) i δ V)
    (hg : (T.wide S).PoleGrowth i 0 ((T.wide S).active i δ) ((T.wide S).eval (pairOrd ord) V)) :
    T.PoleGrowth i 0 (T.active i δ) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨N,H,hH,K,hK,he⟩ := hg
  refine ⟨N,H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.active_packaged_joint hv,(T.every_wide S (O := T.active i δ)).mp he] with x hx he
  rw [eval_mean,show H*T.re i x+(K+‖M‖)=‖M‖+(H*T.re i x+K) by ring,Real.exp_add]
  obtain ⟨t,ht⟩ := max_norm M (T.packaged S ord V x)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_left_comm,hx]
  exact mul_le_mul_of_nonneg_left (he t.val t.property) (Real.exp_pos _).le
variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [m.NeBot] {K : Set Y}
omit [CompactSpace S] in
lemma active_joint_path (ho : T.OnBand ord K 0) (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    ∀ᶠ x in T.points 0 (T.active i δ), ∀ t ∈ S, ContDiffAt ℝ 1
      (fun u : ℂ × X => T.loose V x.1 (u.1,ord (x.1,u.1),u.2)) (x.2,t) := by
  filter_upwards [T.active_joint_wide hv,(ho.higher (Fin.zero_le i)).hol.filter_mono (T.active_zone _ _ _)] with x hx ho t ht
  have hu : ContDiffAt ℝ 1 (fun u : ℂ × X => ord (x.1,u.1)) (x.2,t) :=
    ContDiffAt.comp (f := Prod.fst) (x.2,t) ho.restrictScalars.contDiffAt contDiffAt_fst
  exact ContDiffAt.comp (f := fun u : ℂ × X => (u.1,ord (x.1,u.1),u.2)) _ (hx t ht)
    (contDiffAt_fst.prodMk (hu.prodMk contDiffAt_snd))
variable [Nonempty S]
theorem active_mean_regular (ho : T.OnBand ord K 0) (hv : (T.wide S).JointWithin (pairOrd ord) i δ V)
    (hg : (T.wide S).ActiveRow i δ ((T.wide S).eval (pairOrd ord) V)) :
    T.ActiveRow i δ (T.eval ord (Tree.meanRow M V)) := by
  have hh := T.active_joint_path ho hv
  refine ⟨⟨hh.mono (fun x hx => smooth_mean M hx),T.active_mean_pole_growth M hv hg.pole.growth,?_⟩,
    fun hi => T.active_mean_growth M hv (hg.outer hi)⟩
  obtain ⟨ε,he,r,hr,hc⟩ := hg.pole.costs
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hh,(T.every_wide S (O := T.active i δ)).mp hc,
    T.cost i 0 (T.active i δ) he (half_pos hr) (norm_nonneg M),
    (T.val_large i 0 (T.active i δ)).eventually_ge_atTop 0] with x hx hc hw hn
  obtain ⟨v,hd,hv⟩ := dbar_mean M hx
  change delta (T.eval ord (Tree.meanRow M V)) x = M v at hd
  rw [hd]
  obtain ⟨t,ht⟩ := max_norm M v
  have hs := hc _ t.property
  change T.LocalCost i ε r x (CauchyGreen.dbar (fun w => T.loose V x.1 (w,ord (x.1,w),t.val)) x.2) at hs
  rw [← hv t] at hs
  rcases hs with hz | ⟨W,hW,hb⟩
  · rw [hz,norm_zero,mul_zero] at ht
    exact .inl (norm_le_zero_iff.mp ht)
  obtain ⟨_,hj,_,hk⟩ := hw W hW
  refine .inr ⟨W,hW,ht.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_)⟩
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg (norm_nonneg M) (add_nonneg hj hn)]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.ActiveAverage
section -- module Hilbert16.Transfer.Gevrey.JetBounds
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {n k : ℕ} {A B : ℝ}
theorem jet_comp {f : E → F} {g : F → G} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g (f x)) (hk : k ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ A^i)
    (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ (k.factorial:ℝ)*B*A^k := by
  obtain ⟨D,hD,hd,hy⟩ := eventually_nhds_iff.mp (hg.eventually (by simp))
  obtain ⟨O,hO,ho,hx⟩ := eventually_nhds_iff.mp
    ((hf.eventually (by simp)).and (hf.continuousAt.eventually (hd.mem_nhds hy)))
  have h' : ContDiffOn ℝ n f O := fun z hz => (hO z hz).1.contDiffWithinAt
  have h'' : ContDiffOn ℝ n g D := fun z hz => (hD z hz).contDiffWithinAt
  rw [← iteratedFDerivWithin_of_isOpen k ho hx]
  refine norm_iteratedFDerivWithin_comp_le h'' h' (by exact_mod_cast hk) hd.uniqueDiffOn
    ho.uniqueDiffOn (fun z hz => (hO z hz).2) hx ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hd hy]
    exact hb i hi
  intro i hi hi'
  rw [iteratedFDerivWithin_of_isOpen i ho hx]
  exact ha i hi hi'
theorem jet_mul {f g : E → ℂ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hk : k ≤ n)
    (ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ A) (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun x => f x * g x) x‖ ≤ (2:ℝ)^k * A * B := by
  obtain ⟨O,hO,ho,hx⟩ := eventually_nhds_iff.mp ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  have h' : ContDiffOn ℝ n f O := fun z hz => (hO z hz).1.contDiffWithinAt
  have h'' : ContDiffOn ℝ n g O := fun z hz => (hO z hz).2.contDiffWithinAt
  have hA := (norm_nonneg _).trans (ha k le_rfl)
  have he := norm_iteratedFDerivWithin_mul_le h' h'' ho.uniqueDiffOn hx (n := k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k ho hx] at he
  refine he.trans ?_
  have hh : (2:ℝ)^k = ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose k).symm
  rw [hh,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [iteratedFDerivWithin_of_isOpen j ho hx,iteratedFDerivWithin_of_isOpen (k-j) ho hx]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
lemma jet_sub_const {f : E → F} (hf : ContDiffAt ℝ n f x) (hk : k ≤ n) (hp : k ≠ 0) (u : F) :
    iteratedFDeriv ℝ k (fun y => f y-u) x = iteratedFDeriv ℝ k f x := by
  change iteratedFDeriv ℝ k (f - (fun _ => u)) x = _
  rw [iteratedFDeriv_sub_apply (i := k) (hf.of_le (by exact_mod_cast hk)) contDiffAt_const,
    iteratedFDeriv_const_of_ne hp,Pi.zero_apply,sub_zero]
end Hilbert16.Transfer.Gevrey
end
end -- module Hilbert16.Transfer.Gevrey.JetBounds
section -- module Hilbert16.Flags.ExponentialJets
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α I E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {l : Filter α} {V : α → ℝ}
public def ExpBound (l : Filter α) (V : α → ℝ) (h : α → E) :=
  ∃ C,∀ᶠ x in l,‖h x‖ ≤ Real.exp (C*V x)
namespace ExpBound
variable {g : α → E} {h : α → F}
theorem of_le (hg : ExpBound l V g) (he : ∀ᶠ x in l,‖h x‖ ≤ ‖g x‖) : ExpBound l V h := by
  obtain ⟨C,hg⟩ := hg
  exact ⟨C,(he.and hg).mono fun _ h => h.1.trans h.2⟩
theorem bounded (hv : Tendsto V l atTop) {B : ℝ} (h : ∀ᶠ x in l,‖g x‖ ≤ B) : ExpBound l V g := by
  exact ⟨1,(h.and ((Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop B)).mono
    fun x h => by rw [one_mul]; exact h.1.trans h.2⟩
theorem const (hv : Tendsto V l atTop) (a : E) : ExpBound l V (fun _ => a) :=
  bounded hv (B:=‖a‖) (.of_forall fun _ => le_rfl)
theorem prod (hg : ExpBound l V g) (hh : ExpBound l V h) {f : α → G}
    (he : ∀ᶠ x in l,‖f x‖ ≤ ‖g x‖*‖h x‖) : ExpBound l V f := by
  obtain ⟨a,hg⟩ := hg
  obtain ⟨b,hh⟩ := hh
  refine ⟨a+b,?_⟩
  filter_upwards [hg,hh,he] with x hg hh he
  rw [add_mul,Real.exp_add];exact he.trans (mul_le_mul hg hh (norm_nonneg _) (Real.exp_pos _).le)
theorem common [Finite I] {f : I → α → E} (hv : Tendsto V l atTop) (hf : ∀ i,ExpBound l V (f i)) :
    ∃ C ≥ (0:ℝ),∀ᶠ x in l,∀ i,‖f i x‖ ≤ Real.exp (C*V x) := by
  choose c hc using hf
  obtain ⟨a,ha⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 0 a,le_max_left _ _,?_⟩
  filter_upwards [eventually_all.mpr hc,hv.eventually_ge_atTop 0] with x hx hv i
  exact (hx i).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((ha (mem_range_self i)).trans (le_max_right _ _)) hv))
theorem add {h : α → E} (hg : ExpBound l V g) (hh : ExpBound l V h) (hv : Tendsto V l atTop) :
    ExpBound l V (fun x => g x+h x) := by
  obtain ⟨a,hg⟩ := hg
  obtain ⟨b,hh⟩ := hh
  refine ⟨max a b + 1,?_⟩
  filter_upwards [hg,hh,hv.eventually_ge_atTop 1] with x hg hh hx
  have hx' : 0 ≤ V x := zero_le_one.trans hx
  have hu : 2 ≤ Real.exp (V x) := by linarith [Real.add_one_le_exp (V x)]
  rw [add_mul,one_mul,Real.exp_add]
  refine (norm_add_le _ _).trans ((add_le_add hg hh).trans ?_)
  calc
    _ ≤ Real.exp (max a b*V x)+Real.exp (max a b*V x) := by gcongr <;> simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hu (Real.exp_pos (max a b*V x)).le]
end ExpBound
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {x : α → E} {f : α → E → F} {N : ℕ}
public structure ExpJets (l : Filter α) (V : α → ℝ) (N : ℕ) (f : α → E → F) (x : α → E) : Prop where
  regular : ∀ᶠ a in l,ContDiffAt ℝ N (f a) (x a)
  size : ∀ k ≤ N,ExpBound l V (fun a => iteratedFDeriv ℝ k (f a) (x a))
namespace ExpJets
theorem common (h : ExpJets l V N f x) (hv : Tendsto V l atTop) :
    ∃ C ≥ (0:ℝ),∀ᶠ a in l,∀ k ≤ N,‖iteratedFDeriv ℝ k (f a) (x a)‖ ≤ Real.exp (C*V a) := by
  obtain ⟨C,hC,h⟩ := ExpBound.common (f:=fun (i : Fin (N+1)) a => ‖iteratedFDeriv ℝ i.val (f a) (x a)‖)
    hv (fun i => (h.size i.val (by omega)).of_le (.of_forall fun _ => by simp))
  exact ⟨C,hC,h.mono fun a h k hk => by simpa using h ⟨k,by omega⟩⟩
theorem const (c : α → F) (hc : ExpBound l V c) : ExpJets l V N (fun a _ => c a) x := by
  refine ⟨.of_forall fun _ => contDiffAt_const,fun k _ => hc.of_le (.of_forall fun _ => ?_)⟩
  by_cases h : k = 0
  · subst k;rw [norm_iteratedFDeriv_zero]
  rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero];exact norm_nonneg _
theorem at_limit {y : E} {f : E → F} (hv : Tendsto V l atTop) (hx : Tendsto x l (𝓝 y))
    (hf : ContDiffAt ℝ N f y) : ExpJets l V N (fun _ => f) x := by
  refine ⟨hx.eventually (hf.eventually (by simp)),fun k hk => ?_⟩
  have hh := ((hf.continuousAt_iteratedFDeriv (k:=k) (by exact_mod_cast hk)).norm.tendsto.comp hx)
  exact ExpBound.bounded hv (hh.eventually_le_const (lt_add_one _))
theorem comp {g : α → F → G} (hg : ExpJets l V N g (fun a => f a (x a)))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) : ExpJets l V N (fun a => g a ∘ f a) x := by
  refine ⟨(hg.regular.and hf.regular).mono (fun a h => h.1.comp _ h.2),fun k hk => ?_⟩
  obtain ⟨B,_,hb⟩ := hg.common hv
  obtain ⟨A,hA,ha⟩ := hf.common hv
  refine ⟨1+B+k*A,?_⟩
  have he := (Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop (k.factorial:ℝ)
  filter_upwards [hg.regular,hf.regular,hv.eventually_ge_atTop 0,ha,hb,he] with a hg hf hv ha hb he
  have h₁ : 1 ≤ Real.exp (A*V a) := Real.one_le_exp_iff.mpr (mul_nonneg hA hv)
  have h := Transfer.Gevrey.jet_comp (A:= Real.exp (A*V a)) hf hg hk
    (fun i h hi => (ha _ (hi.trans hk)).trans (by simpa using pow_le_pow_right₀ h₁ h))
    (fun i hi => hb i (hi.trans hk))
  rw [add_mul,add_mul,one_mul,mul_assoc,Real.exp_add,Real.exp_add,Real.exp_nat_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (by positivity))
end ExpJets
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.ExponentialJets
section -- module Hilbert16.Flags.ExponentialFamilies
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.ExpJets
variable {α I E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {l : Filter α} {V : α → ℝ} {x : α → E} {f g : α → E → F} {N : ℕ}
theorem add (hf : ExpJets l V N f x) (hg : ExpJets l V N g x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => f a t + g a t) x := by
  refine ⟨(hf.regular.and hg.regular).mono (fun _ h => h.1.add h.2),fun k hk => ?_⟩
  apply ((hf.size k hk).add (hg.size k hk) hv).of_le
  filter_upwards [hf.regular,hg.regular] with a hf hg
  change ‖iteratedFDeriv ℝ k (f a + g a) (x a)‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hk)) (hg.of_le (by exact_mod_cast hk))]
theorem fin_sum {f : I → α → E → F} (s : Finset I)
    (hf : ∀ i ∈ s,ExpJets l V N (f i) x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => ∑ i ∈ s,f i a t) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (x:=x) (N:=N) (fun _ => (0:F)) (ExpBound.const hv 0)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) hv
theorem smul {f : α → E → ℂ} (hf : ExpJets l V N f x) (c : ℂ) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => c*f a t) x := by
  refine ⟨hf.regular.mono (fun _ h => h.const_smul c),fun k hk => ?_⟩
  apply (ExpBound.const hv c).prod (hf.size k hk)
  filter_upwards [hf.regular] with a ha
  change ‖iteratedFDeriv ℝ k (c • f a) (x a)‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (ha.of_le (by exact_mod_cast hk)),norm_smul]
theorem prodMk {g : α → E → G} (hf : ExpJets l V N f x) (hg : ExpJets l V N g x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t => (f a t,g a t)) x := by
  refine ⟨(hf.regular.and hg.regular).mono (fun _ h => h.1.prodMk h.2),fun k hk => ?_⟩
  obtain ⟨A,ha⟩ := hf.size k hk
  obtain ⟨B,hb⟩ := hg.size k hk
  refine ⟨max A B,?_⟩
  filter_upwards [hf.regular,hg.regular,ha,hb,hv.eventually_ge_atTop 0] with a hf hg ha hb hv
  rw [iteratedFDeriv_prodMk hf hg (by exact_mod_cast hk)]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  exact max_le ((iteratedFDeriv ℝ k (f a) (x a)).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    (ha.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A B) hv))) (by positivity)))
    ((iteratedFDeriv ℝ k (g a) (x a)).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right
    (hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right A B) hv))) (by positivity)))
theorem pi [Fintype I] {f : I → α → E → F} (hf : ∀ i,ExpJets l V N (f i) x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a t i => f i a t) x := by
  have he : ∀ᶠ a in l,ContDiffAt ℝ N (fun t i => f i a t) (x a) :=
    (eventually_all.mpr fun i => (hf i).regular).mono fun _ h => contDiffAt_pi.mpr h
  refine ⟨he,fun k hk => ?_⟩
  obtain ⟨C,_,hc⟩ := ExpBound.common hv (fun i => (hf i).size k hk)
  refine ⟨C,?_⟩
  filter_upwards [he,hc] with a he hc
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v; refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let p : (I → F) →L[ℝ] F := ContinuousLinearMap.proj i
  have he' := p.iteratedFDeriv_comp_left he (i:=k) (by exact_mod_cast hk)
  have he'' : iteratedFDeriv ℝ k (fun t i => f i a t) (x a) v i = iteratedFDeriv ℝ k (f i a) (x a) v :=
    DFunLike.congr_fun he'.symm v
  rw [he'']
  exact ((iteratedFDeriv ℝ k (f i a) (x a)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hc i) (by positivity))
end Hilbert16.Flags.ExpJets
end
end -- module Hilbert16.Flags.ExponentialFamilies
section -- module Hilbert16.Flags.ExponentialChain
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.ExpJets
variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter α} {V : α → ℝ} {x : α → E} {f g : α → E → F} {N : ℕ}
theorem congr (hf : ExpJets l V N f x) (he : ∀ᶠ a in l,f a =ᶠ[𝓝 (x a)] g a) :
    ExpJets l V N g x := by
  refine ⟨(hf.regular.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm,fun k hk => ?_⟩
  exact (hf.size k hk).of_le (he.mono fun _ h => by rw [(h.iteratedFDeriv ℝ k).eq_of_nhds])
lemma derivative_exp (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k Complex.exp z‖ = ‖Complex.exp z‖ * ‖iteratedFDeriv ℝ k Complex.exp 0‖ := by
  have he := iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=Complex.exp) k z 0
  have hh : (fun w : ℂ => Complex.exp (z+w)) = Complex.exp z • Complex.exp := by ext w;exact Complex.exp_add _ _
  rw [add_zero,hh,iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ k Complex.exp 0 by fun_prop)] at he
  rw [← he,norm_smul]
theorem exponential {f : α → E → ℂ} (hf : ExpJets l V N f x) (hv : Tendsto V l atTop)
    (hb : ExpBound l V (fun a => Complex.exp (f a (x a)))) : ExpJets l V N (fun a w => Complex.exp (f a w)) x := by
  have he : ExpJets l V N (fun _ => Complex.exp) (fun a => f a (x a)) := by
    refine ⟨.of_forall (fun _ => by fun_prop),fun k _ => ?_⟩
    exact hb.prod (ExpBound.const hv (iteratedFDeriv ℝ k Complex.exp 0)) (.of_forall fun _ => (derivative_exp _ _).le)
  exact he.comp hf hv
end Hilbert16.Flags.ExpJets
end
end -- module Hilbert16.Flags.ExponentialChain
section -- module Hilbert16.Flags.JetLoss
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α X E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {f g : α → X → E} {N : ℕ}
public structure JetLoss (l : Filter α) (V W : α → ℝ) (N : ℕ) (f : α → X → E) (x : α → X) : Prop where
  regular : ∀ᶠ a in l,ContDiffAt ℝ N (f a) (x a)
  size : ∃ C,∀ᶠ a in l,∀ k ≤ N,‖iteratedFDeriv ℝ k (f a) (x a)‖ ≤ Real.exp (C*V a)*W a
lemma ExpJets.loss (h : ExpJets l V N f x) (hv : Tendsto V l atTop) : JetLoss l V 1 N f x := by
  obtain ⟨C,_,hc⟩ := h.common hv
  exact ⟨h.regular,C,by simpa only [Pi.one_apply,mul_one] using hc⟩
lemma JetLoss.unweighted (h : JetLoss l V 1 N f x) : ExpJets l V N f x := by
  obtain ⟨C,hc⟩ := h.size
  exact ⟨h.regular,fun k hk => ⟨C,hc.mono fun _ h => by simpa using h k hk⟩⟩
lemma JetLoss.nonneg (h : JetLoss l V W N f x) : ∀ᶠ a in l,0 ≤ W a := by
  obtain ⟨C,hc⟩ := h.size
  exact hc.mono fun _ h => nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h N le_rfl)) (Real.exp_pos _)
lemma JetLoss.congr (h : JetLoss l V W N f x) (he : ∀ᶠ a in l,f a =ᶠ[𝓝 (x a)] g a) : JetLoss l V W N g x := by
  obtain ⟨C,hc⟩ := h.size
  refine ⟨(h.regular.and he).mono (fun _ h => h.1.congr_of_eventuallyEq h.2.symm),C,?_⟩
  filter_upwards [he,hc] with a he hc k hk
  rw [← (he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hc k hk
lemma JetLoss.lower {k : ℕ} (h : JetLoss l V W N f x) (hk : k ≤ N) : JetLoss l V W k f x := by
  obtain ⟨C,hc⟩ := h.size
  exact ⟨h.regular.mono (fun _ h => h.of_le (by exact_mod_cast hk)),C,hc.mono fun _ h j hj => h j (hj.trans hk)⟩
lemma ExpJets.lower {k : ℕ} (h : ExpJets l V N f x) (hk : k ≤ N) : ExpJets l V k f x :=
  ⟨h.regular.mono (fun _ h => h.of_le (by exact_mod_cast hk)),fun j hj => h.size j (hj.trans hk)⟩
lemma JetLoss.diff (h : JetLoss l V W (N+1) f x) : JetLoss l V W N (fun a => fderiv ℝ (f a)) x := by
  obtain ⟨C,hc⟩ := h.size
  refine ⟨h.regular.mono (fun _ h => h.fderiv_right (by simp)),C,?_⟩
  filter_upwards [hc] with a hc j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact hc _ (by omega)
lemma ExpJets.next (hv : ExpBound l V (fun a => f a (x a)))
    (hd : ExpJets l V N (fun a => fderiv ℝ (f a)) x)
    (ha : ∀ᶠ a in l,ContDiffAt ℝ (N+1:ℕ) (f a) (x a)) : ExpJets l V (N+1) f x := by
  refine ⟨ha,fun k hk => ?_⟩
  cases k with
  | zero => exact hv.of_le (.of_forall fun _ => (norm_iteratedFDeriv_zero ..).le)
  | succ k => exact (hd.size k (by omega)).of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_fderiv])
lemma JetLoss.add (h : JetLoss l V W N f x) (h' : JetLoss l V W N g x) (hv : Tendsto V l atTop) :
    JetLoss l V W N (fun a => f a+g a) x := by
  obtain ⟨B,hb⟩ := h.size
  obtain ⟨C,hc⟩ := h'.size
  have he (c : ℝ) : ExpBound l V (fun a => Real.exp (c*V a)) :=
    ⟨c,.of_forall fun _ => (Real.norm_of_nonneg (Real.exp_pos _).le).le⟩
  obtain ⟨D,hd⟩ := (he B).add (he C) hv
  refine ⟨(h.regular.and h'.regular).mono (fun _ h => h.1.add h.2),D,?_⟩
  filter_upwards [h.regular,h'.regular,hb,hc,hd,h.nonneg] with a hf hg hb hc hd hw j hj
  rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj))]
  refine (norm_add_le _ _).trans ((add_le_add (hb j hj) (hc j hj)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) hw
lemma JetLoss.linear (h : JetLoss l V W N f x) (hv : Tendsto V l atTop) (L : E →L[ℝ] F) :
    JetLoss l V W N (fun a => L ∘ f a) x := by
  obtain ⟨C,hc⟩ := h.size
  refine ⟨h.regular.mono (fun _ h => L.contDiff.contDiffAt.comp _ h),1+C,?_⟩
  filter_upwards [h.regular,hc,(Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop ‖L‖] with a hf hc hl k hk
  rw [add_mul,one_mul,Real.exp_add,mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast hk)).trans
    (mul_le_mul hl (hc k hk) (norm_nonneg _) (Real.exp_pos _).le)
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.JetLoss
section -- module Hilbert16.Implicit.Operations
noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit
variable {ι : Type}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → X} {k : ℕ}
  {f g : X → E} {u v : X → F}
namespace Jets
theorem neg (hf : Jets l U a x y k f g) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => -f z) (fun z => -g z) :=
  hf.linear hU (-ContinuousLinearMap.id ℝ E)
theorem sub {h j : X → E} (hf : Jets l U a x y k f g) (hh : Jets l U a x y k h j)
    (hU : Tendsto U l atTop) : Jets l U a x y k (fun z => f z - h z) (fun z => g z - j z) := by
  simpa only [sub_eq_add_neg] using hf.add (hh.neg hU) hU
theorem bilin (hf : Jets l U a x y k f g) (hv : Jets l U a x y k u v)
    (hU : Tendsto U l atTop) (L : E →L[ℝ] F →L[ℝ] G) :
    Jets l U a x y k (fun z => L (f z) (u z)) (fun z => L (g z) (v z)) := by
  induction k generalizing E F G with
  | zero => exact hf.value.bilin hv.value hU L
  | succ k ih =>
    have h₁ := ih (hf.lower.linear hU L) hv.2.2.2 (ContinuousLinearMap.compL ℝ X F G)
    have h₂ := ih (hv.lower.linear hU L.flip) hf.2.2.2 (ContinuousLinearMap.compL ℝ X E G)
    refine construct (hf.1.bilin hv.1 hU L) ?_ ?_ (h₁.add h₂ hU)
    · filter_upwards [hf.2.1,hv.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
    · filter_upwards [hf.2.2.1,hv.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
theorem clmComp {b c : X → F →L[ℝ] G} {h j : X → E →L[ℝ] F}
    (hb : Jets l U a x y k b c) (hh : Jets l U a x y k h j) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => (b z).comp (h z)) (fun z => (c z).comp (j z)) :=
  hb.bilin hh hU (ContinuousLinearMap.compL ℝ E F G)
theorem clmProd {b c : X → E →L[ℝ] F} {h j : X → E →L[ℝ] G}
    (hb : Jets l U a x y k b c) (hh : Jets l U a x y k h j) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => (b z).prod (h z)) (fun z => (c z).prod (j z)) := by
  let i := ContinuousLinearMap.inl ℝ F G
  let j' := ContinuousLinearMap.inr ℝ F G
  have he (b : X → E →L[ℝ] F) (h : X → E →L[ℝ] G) :
      (fun z => (b z).prod (h z)) = fun z => i.comp (b z) + j'.comp (h z) := by
    funext z
    ext t <;> simp [i,j']
  rw [he,he]
  exact ((const hU i).clmComp hb hU).add ((const hU j').clmComp hh hU) hU
private theorem chain {b : E → F} (hb : NearDiff l (f ∘ x) b) (hf : NearDiff l x f) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (b ∘ f) ((fderiv ℝ b (f z)).comp (fderiv ℝ f z)) z := by
  filter_upwards [hb,hf] with i h₁ h₂
  have hd : DifferentiableAt ℝ f (x i) := h₂.self_of_nhds
  filter_upwards [hd.continuousAt.eventually h₁,h₂] with z hz hw
  exact hz.hasFDerivAt.comp z hw.hasFDerivAt
/-- No growth estimate is needed on the argument values. -/
theorem comp_succ {b c : E → F} (hb : Jets l U a (f ∘ x) (g ∘ y) (k+1) b c)
    (hf : NearDiff l x f) (hg : NearDiff l y g)
    (hd : Jets l U a x y k (fderiv ℝ f) (fderiv ℝ g)) (hU : Tendsto U l atTop) :
    Jets l U a x y (k+1) (b ∘ f) (c ∘ g) := by
  induction k generalizing F with
  | zero =>
    have h : Jets l U a x y 0 (fderiv ℝ b ∘ f) (fderiv ℝ c ∘ g) := hb.2.2.2
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd hU)
  | succ k ih =>
    have h := ih hb.2.2.2 hd.lower
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd hU)
theorem comp {b c : E → F} (hb : Jets l U a (f ∘ x) (g ∘ y) k b c)
    (hf : Jets l U a x y k f g) (hU : Tendsto U l atTop) :
    Jets l U a x y k (b ∘ f) (c ∘ g) := by
  cases k with
  | zero => exact hb
  | succ k => exact hb.comp_succ hf.2.1 hf.2.2.1 hf.2.2.2 hU
end Jets
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Operations
section -- module Hilbert16.Implicit.Inversion
noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit
variable {ι : Type} {R : Type} [NormedRing R]
  {l : Filter ι} {U : ι → ℝ} {a : ℝ} {u v : ι → R}
theorem Compared.inverse (h : Compared l U a u v) (hu : ∀ᶠ i in l, IsUnit (u i))
    (hv : ∀ᶠ i in l, IsUnit (v i)) (hu' : Rate l U 0 (Ring.inverse ∘ u))
    (hv' : Rate l U 0 (Ring.inverse ∘ v)) :
    Compared l U a (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  have he : Rate l U a (fun i => v i - u i) := by
    simpa only [neg_sub] using h.diff.neg
  let t := fun i => Ring.inverse (u i) * (v i - u i)
  have h₁ := hu'.product (v := t) he (Eventually.of_forall fun i => norm_mul_le _ _)
  have h₂ := h₁.product (v := fun i => t i * Ring.inverse (v i)) hv' (Eventually.of_forall fun i => norm_mul_le _ _)
  rw [zero_add,add_zero] at h₂
  refine ⟨hu',hv',h₂.congr ?_⟩
  filter_upwards [hu,hv] with i hi hj
  exact (Ring.inverse_sub_inverse (iff_of_true hi hj)).symm
variable [NormedAlgebra ℝ R] [CompleteSpace R]
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x y : ι → X} {k : ℕ} {f g : X → R}
private theorem inverse_derivative (hf : NearDiff l x f) (hu : ∀ᶠ i in l, IsUnit (f (x i))) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (Ring.inverse ∘ f)
        ((-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f z)) (Ring.inverse (f z))).comp
          (fderiv ℝ f z)) z := by
  filter_upwards [hf,hu] with i hi hu
  have hc : ContinuousAt f (x i) := hi.self_of_nhds.continuousAt
  filter_upwards [hi,hc.eventually (Units.isOpen.eventually_mem hu)] with z hd hunit
  have hj : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f z)) (Ring.inverse (f z))) (f z) := by
    obtain ⟨v,hv⟩ := hunit
    rw [← hv,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse v
  exact hj.comp z hd.hasFDerivAt
theorem Jets.inverse (h : Jets l U a x y k f g) (hU : Tendsto U l atTop)
    (hu : ∀ᶠ i in l, IsUnit (f (x i))) (hv : ∀ᶠ i in l, IsUnit (g (y i)))
    (hu' : Rate l U 0 (Ring.inverse ∘ f ∘ x)) (hv' : Rate l U 0 (Ring.inverse ∘ g ∘ y)) :
    Jets l U a x y k (Ring.inverse ∘ f) (Ring.inverse ∘ g) := by
  induction k with
  | zero => exact h.value.inverse hu hv hu' hv'
  | succ k ih =>
    have hi := ih h.lower
    have hm := (hi.bilin hi hU (ContinuousLinearMap.mulLeftRight ℝ R)).neg hU
    exact construct hi.value (inverse_derivative h.2.1 hu) (inverse_derivative h.2.2.1 hv)
      (hm.clmComp h.2.2.2 hU)
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Inversion
section -- module Hilbert16.Implicit.Graph
noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit
variable {ι : Type}
variable {P E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → P} {k : ℕ}
  {s t : P → E} {K L : P × E → E}
public def graph (s : P → E) (p : P) := (p,s p)
theorem NearDiff.graph (hs : NearDiff l x s) :
    NearDiff l x (graph s) ∧
      NearEq l x (fun p => (ContinuousLinearMap.id ℝ P).prod (fderiv ℝ s p)) (fderiv ℝ (graph s)) :=
  NearDiff.has (hs.mono fun _ hi => hi.mono fun p hp => (hasFDerivAt_id p).prodMk hp.hasFDerivAt)
theorem Jets.graph {b c : P × E → F}
    (hb : Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) k b c)
    (hs : Jets l U a x y k s t) (hU : Tendsto U l atTop) :
    Jets l U a x y k (b ∘ graph s) (c ∘ graph t) := by
  cases k with
  | zero => exact hb
  | succ k =>
    obtain ⟨h₁,e₁⟩ := hs.2.1.graph
    obtain ⟨h₂,e₂⟩ := hs.2.2.1.graph
    exact hb.comp_succ h₁ h₂
      (((const hU (ContinuousLinearMap.id ℝ P)).clmProd hs.2.2.2 hU).congr e₁ e₂) hU
/-- The equation and the first derivative are required only in a
neighbourhood of the selected point. -/
public structure RegularAt (K : P × E → E) (s : P → E) (p : P) : Prop where
  eqn : ∀ᶠ q in 𝓝 p, K (q,s q) = 0
  root : DifferentiableAt ℝ s p
  field : DifferentiableAt ℝ K (p,s p)
  invertible : IsUnit (ds K (p,s p))
variable {p : P}
theorem RegularAt.equation (H : RegularAt K s p) (v : P) :
    dp K (p,s p) v + ds K (p,s p) (fderiv ℝ s p v) = 0 := by
  have hd := H.field.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk H.root.hasFDerivAt)
  have he : (fun _ => (0:E)) =ᶠ[𝓝 p] K ∘ graph s := H.eqn.mono fun q hq => hq.symm
  have h := congrArg (fun D : P →L[ℝ] E => D v)
    ((hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const (0:E) p))
  change fderiv ℝ K (p,s p) (v,fderiv ℝ s p v) = 0 at h
  rw [show (v,fderiv ℝ s p v) = (v,0) + (0,fderiv ℝ s p v) by simp,map_add] at h
  exact h
theorem RegularAt.derivative (H : RegularAt K s p) :
    HasFDerivAt s (-(Ring.inverse (ds K (p,s p))).comp (dp K (p,s p))) p := by
  refine H.root.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hi := congrArg (fun A : E →L[ℝ] E => A (fderiv ℝ s p v))
    (Ring.inverse_mul_cancel _ H.invertible)
  change Ring.inverse (ds K (p,s p)) (ds K (p,s p) (fderiv ℝ s p v)) = fderiv ℝ s p v at hi
  rw [eq_neg_of_add_eq_zero_right (H.equation v),map_neg] at hi
  exact hi.symm
public structure RegularAlong (l : Filter ι) (U : ι → ℝ) (x : ι → P) (K : P × E → E)
    (s : P → E) : Prop where
  regular : ∀ᶠ i in l, ∀ᶠ p in 𝓝 (x i), RegularAt K s p
  loss : Rate l U 0 (Ring.inverse ∘ ds K ∘ graph s ∘ x)
theorem RegularAlong.unit (h : RegularAlong l U x K s) :
    ∀ᶠ i in l, IsUnit (ds K (x i,s (x i))) :=
  h.regular.mono fun _ hi => hi.self_of_nhds.invertible
variable [CompleteSpace E]
/-- A comparison of the equation derivatives at the two selected points
and of the two values of the roots propagates to one higher order. -/
theorem Jets.implicit (hU : Tendsto U l atTop)
    (hs : RegularAlong l U x K s) (ht : RegularAlong l U y L t)
    (h₀ : Compared l U a (s ∘ x) (t ∘ y))
    (hK : Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) k (fderiv ℝ K) (fderiv ℝ L)) :
    Jets l U a x y (k+1) s t := by
  have step (n : ℕ) (h : Jets l U a x y n s t)
      (hK : Jets l U a (Implicit.graph s ∘ x) (Implicit.graph t ∘ y) n (fderiv ℝ K) (fderiv ℝ L)) :
      Jets l U a x y (n+1) s t := by
    have hd := hK.graph h hU
    have hi := hd.clmComp (const hU (ContinuousLinearMap.inr ℝ P E)) hU
    have hj := hd.clmComp (const hU (ContinuousLinearMap.inl ℝ P E)) hU
    have ha := hi.inverse hU hs.unit ht.unit hs.loss ht.loss
    exact construct h₀ (hs.regular.mono fun _ hi => hi.mono fun _ h => h.derivative)
      (ht.regular.mono fun _ hi => hi.mono fun _ h => h.derivative) ((ha.clmComp hj hU).neg hU)
  induction k with
  | zero => exact step 0 h₀ hK
  | succ k ih => exact step (k+1) (ih hK.lower) hK
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Graph
section -- module Hilbert16.Flags.JetLossGraph
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α X E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {f g : α → X → E} {N : ℕ}
theorem JetLoss.comp_with {g : α → E → F} (hg : JetLoss l V W N g (fun a => f a (x a)))
    (hf : ∀ᶠ a in l,ContDiffAt ℝ N (f a) (x a)) (hv : Tendsto V l atTop)
    {A : ℝ} (hA : 0 ≤ A)
    (he : ∀ᶠ a in l,∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (f a) (x a)‖ ≤ Real.exp (A*V a)) :
    JetLoss l V W N (fun a => g a ∘ f a) x := by
  obtain ⟨B,hb⟩ := hg.size
  refine ⟨(hg.regular.and hf).mono (fun a h => h.1.comp _ h.2),1+B+N*A,?_⟩
  have h' := (Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop (N.factorial:ℝ)
  filter_upwards [hg.regular,hf,hv.eventually_ge_atTop 0,he,hb,h',hg.nonneg] with a hg hf hv ha hb he hw k hk
  have h₁ : 1 ≤ Real.exp (A*V a) := Real.one_le_exp_iff.mpr (mul_nonneg hA hv)
  have h := Transfer.Gevrey.jet_comp (A:=Real.exp (A*V a)) hf hg hk
    (fun i h hi => (ha _ h (hi.trans hk)).trans (by simpa using pow_le_pow_right₀ h₁ h))
    (fun i hi => hb i (hi.trans hk))
  rw [add_mul,add_mul,one_mul,mul_assoc,Real.exp_add,Real.exp_add,Real.exp_nat_mul]
  have h₂ : (k.factorial:ℝ) ≤ Real.exp (V a) := le_trans (by exact_mod_cast Nat.factorial_le hk) he
  refine h.trans ?_
  calc
    _ ≤ Real.exp (V a) * (Real.exp (B*V a)*W a) * Real.exp (A*V a)^N := by gcongr
    _ = _ := by ring
theorem JetLoss.comp {g : α → E → F} (hg : JetLoss l V W N g (fun a => f a (x a)))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) : JetLoss l V W N (fun a => g a ∘ f a) x := by
  obtain ⟨A,hA,ha⟩ := hf.common hv
  exact hg.comp_with hf.regular hv hA (ha.mono fun _ h k _ hk => h k hk)
lemma ExpJets.centered_id (hv : Tendsto V l atTop) : ExpJets l V N (fun a t => t-x a) x := by
  refine ⟨.of_forall fun _ => contDiffAt_id.sub contDiffAt_const,fun k _ => ?_⟩
  apply (ExpBound.const hv (iteratedFDeriv ℝ k (id:X → X) 0)).of_le
  refine .of_forall fun a => ?_
  have h := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=(id:X → X)) k (-x a) (x a)
  simp only [id_eq,add_neg_cancel,← sub_eq_add_neg] at h
  rw [h]
theorem JetLoss.graph {g : α → X × E → F} (hg : JetLoss l V W N g (fun a => (x a,f a (x a))))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) :
    JetLoss l V W N (fun a => g a ∘ Implicit.graph (f a)) x := by
  obtain ⟨A,hA,ha⟩ := ((ExpJets.centered_id hv).prodMk hf hv).common hv
  have h₁ : ∀ᶠ a in l,ContDiffAt ℝ N (Implicit.graph (f a)) (x a) :=
    hf.regular.mono fun _ h => contDiffAt_id.prodMk h
  refine hg.comp_with (f:=fun a => Implicit.graph (f a)) h₁ hv hA ?_
  filter_upwards [h₁,ha] with a h ha k hk hN
  have he : (fun t => Implicit.graph (f a) t - (x a,0)) = fun t => (t-x a,f a t) := by ext t <;> simp [Implicit.graph]
  rw [← Transfer.Gevrey.jet_sub_const h hN (by omega) (x a,0),he]
  exact ha _ hN
theorem ExpJets.graph {g : α → X × E → F} (hg : ExpJets l V N g (fun a => (x a,f a (x a))))
    (hf : ExpJets l V N f x) (hv : Tendsto V l atTop) : ExpJets l V N (fun a => g a ∘ Implicit.graph (f a)) x :=
  ((hg.loss hv).graph hf hv).unweighted
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.JetLossGraph
section -- module Hilbert16.Flags.JetLossProduct
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α X E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {f g : α → X → E} {N : ℕ}
private lemma bilin_bound (L : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F} {y : X} {A B : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ N f y) (hg : ContDiffAt ℝ N g y) (hk : k ≤ N)
    (ha : ∀ j ≤ N,‖iteratedFDeriv ℝ j f y‖ ≤ A) (hb : ∀ j ≤ N,‖iteratedFDeriv ℝ j g y‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun t => L (f t) (g t)) y‖ ≤ ‖L‖*2^k*A*B := by
  obtain ⟨O,hO,ho,hy⟩ := eventually_nhds_iff.mp ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  have h' : ContDiffOn ℝ N f O := fun z hz => (hO z hz).1.contDiffWithinAt
  have h'' : ContDiffOn ℝ N g O := fun z hz => (hO z hz).2.contDiffWithinAt
  have hA := (norm_nonneg _).trans (ha k hk)
  have he := L.norm_iteratedFDerivWithin_le_of_bilinear h' h'' ho.uniqueDiffOn hy (n:=k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k ho hy] at he
  refine he.trans ?_
  have hh : (2:ℝ)^k = ∑ j ∈ Finset.range (k+1),(k.choose j:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose k).symm
  rw [mul_assoc ‖L‖,mul_assoc ‖L‖,hh,Finset.sum_mul,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (norm_nonneg L)
  rw [iteratedFDerivWithin_of_isOpen j ho hy,iteratedFDerivWithin_of_isOpen (k-j) ho hy]
  have hj := Finset.mem_range.mp hj
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ (by omega)) (by positivity))
    (hb _ (by omega)) (norm_nonneg _) (by positivity)
lemma JetLoss.bilin {g : α → X → F} (h : JetLoss l V W N f x) (hg : ExpJets l V N g x)
    (hv : Tendsto V l atTop) (L : E →L[ℝ] F →L[ℝ] G) : JetLoss l V W N (fun a t => L (f a t) (g a t)) x := by
  obtain ⟨A,ha⟩ := h.size
  obtain ⟨B,_,hb⟩ := hg.common hv
  refine ⟨(h.regular.and hg.regular).mono (fun _ h => (L.contDiff.contDiffAt.comp _ h.1).clm_apply h.2),1+A+B,?_⟩
  filter_upwards [h.regular,hg.regular,ha,hb,h.nonneg,(Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop (‖L‖*2^N)]
    with a hf hg ha hb hw hc k hk
  rw [add_mul,add_mul,one_mul,Real.exp_add,Real.exp_add]
  refine (bilin_bound L hf hg hk ha hb).trans ?_
  have ht : ‖L‖*2^k ≤ Real.exp (V a) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (norm_nonneg L)).trans hc
  calc
    _ ≤ Real.exp (V a) * (Real.exp (A*V a)*W a)* Real.exp (B*V a) := by gcongr
    _ = _ := by ring
lemma ExpJets.bilin {g : α → X → F} (h : ExpJets l V N f x) (hg : ExpJets l V N g x)
    (hv : Tendsto V l atTop) (L : E →L[ℝ] F →L[ℝ] G) : ExpJets l V N (fun a t => L (f a t) (g a t)) x :=
  ((h.loss hv).bilin hg hv L).unweighted
lemma ExpJets.linear (h : ExpJets l V N f x) (hv : Tendsto V l atTop) (L : E →L[ℝ] F) :
    ExpJets l V N (fun a => L ∘ f a) x := ((h.loss hv).linear hv L).unweighted
lemma ExpJets.diff (h : ExpJets l V (N+1) f x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a => fderiv ℝ (f a)) x := (h.loss hv).diff.unweighted
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.JetLossProduct
section -- module Hilbert16.Flags.Gaussian
noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian
public def kernel (n : ℕ) (z : ℂ) := z^n * Complex.exp (-z^2)
public def jet : ℕ → ℕ → ℂ → ℂ
  | 0,n => kernel n
  | k+1,n => fun z => n * jet k (n-1) z - 2 * jet k (n+1) z
theorem analytic (k n : ℕ) (z : ℂ) : AnalyticAt ℂ (jet k n) z := by
  induction k generalizing n with
  | zero => exact (analyticAt_id.pow _).mul ((analyticAt_id.pow _).neg.cexp)
  | succ k ih => exact (analyticAt_const.mul (ih _)).sub (analyticAt_const.mul (ih _))
theorem symmetric (k n : ℕ) (z : ℂ) : jet k n (conj z) = conj (jet k n z) := by
  induction k generalizing n with
  | zero => simp [jet,kernel,← exp_conj]
  | succ k ih => simp [jet,ih,map_ofNat]
theorem real (k n : ℕ) (x : ℝ) : ((jet k n x).re : ℂ) = jet k n x := by
  have he := congrArg Complex.im (symmetric k n x)
  rw [conj_ofReal,conj_im] at he
  apply Complex.ext
  · rfl
  simp only [ofReal_im]
  linarith
theorem deriv (k n : ℕ) (z : ℂ) : HasDerivAt (jet k n) (jet (k+1) n z) z := by
  induction k generalizing n with
  | zero =>
    have h := ((hasDerivAt_id z).pow n).mul (((hasDerivAt_id z).pow 2).neg.cexp)
    exact h.congr_deriv (by
      simp only [jet,kernel,id_eq,Pi.pow_apply,Pi.mul_apply,Pi.neg_apply,pow_succ,mul_one,Nat.reduceSub,
        Nat.cast_ofNat]
      ring)
  | succ k ih => exact ((ih (n-1)).const_mul (n:ℂ)).sub ((ih (n+1)).const_mul 2)
theorem zero_above {n : ℕ} (k : ℕ) (hk : k < n) : jet k n 0 = 0 := by
  induction k generalizing n with
  | zero => simp [jet,kernel,hk.ne']
  | succ k ih => simp [jet,ih (n := n-1) (by omega),ih (n := n+1) (by omega)]
theorem diagonal (n : ℕ) : jet n n 0 = n.factorial := by
  induction n with
  | zero => simp [jet,kernel]
  | succ n ih =>
    simp [jet,ih,zero_above n (by omega : n < n+1+1),Nat.factorial_succ]
public def decay (z : ℂ) := Real.exp (-‖z‖^2/2)
theorem kernel_bound (n : ℕ) {z : ℂ} {D : ℝ} (hz : |z.im| ≤ D) :
    ‖kernel n z‖ ≤ Real.exp ((n:ℝ)^2 / 2 + 2*D^2) * decay z := by
  have hp : ‖z‖^n ≤ Real.exp (n * ‖z‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) n
  have hi : z.im^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have he : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [kernel,norm_mul,norm_pow,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
  rw [decay,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp only [Complex.neg_re,pow_two,Complex.mul_re]
  nlinarith only [hi,he,sq_nonneg ((n:ℝ)-‖z‖)]
theorem bound (k n : ℕ) (D : ℝ) :
    ∃ M ≥ 0, ∀ z : ℂ, |z.im| ≤ D → ‖jet k n z‖ ≤ M * decay z := by
  induction k generalizing n with
  | zero => exact ⟨_,(Real.exp_pos _).le,fun _ => kernel_bound n⟩
  | succ k ih =>
    obtain ⟨M,hM,hm⟩ := ih (n-1)
    obtain ⟨N,hN,hn⟩ := ih (n+1)
    refine ⟨n*M+2*N,by positivity,fun z hz => (norm_sub_le _ _).trans ?_⟩
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_ofNat,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm z hz) (by positivity))
      (mul_le_mul_of_nonneg_left (hn z hz) (by positivity))
theorem bounded (k n : ℕ) (D : ℝ) :
    ∃ M ≥ 0, ∀ z : ℂ, |z.im| ≤ D → ‖jet k n z‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := bound k n D
  refine ⟨M,hM,fun z hz => (hm z hz).trans (mul_le_of_le_one_right hM ?_)⟩
  exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖z‖])
theorem returns (k n : ℕ) : Tendsto (fun u : ℝ => jet k n u) atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := bound k n 0
  have hd : Tendsto (fun u : ℝ => decay u) atTop (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => u^2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h.atTop_div_const (by norm_num : 0 < (2:ℝ))))
    simpa [decay,comp_def,neg_div] using he
  exact squeeze_zero_norm (fun u => hm u (by simp)) (by simpa using hd.const_mul M)
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.Gaussian
section -- module Hilbert16.Flags.JetInterpolation
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Flags.Gaussian
variable {m : ℕ}
public abbrev Jets (m : ℕ) := Fin m → ℝ
public def system (m : ℕ) : Jets m →ₗ[ℝ] Jets m where
  toFun a i := ∑ j, a j * (jet (i.val+1) (j.val+1) 0).re
  map_add' x y := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [mul_assoc,Finset.mul_sum]
theorem system_injective (m : ℕ) : Injective (system m) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro a ha
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun ha i
    change ∑ j, a j * (jet (i.val+1) (j.val+1) 0).re = 0 at he
    rw [Finset.sum_eq_single i] at he
    · rw [diagonal,Complex.natCast_re] at he
      exact (mul_eq_zero.mp he).resolve_right (by positivity)
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · simp [ih j h]
      simp [zero_above _ (Nat.succ_lt_succ h)]
    simp
public def interpolation (m : ℕ) : Jets m ≃L[ℝ] Jets m :=
  (LinearEquiv.ofBijective (system m) ⟨system_injective m,
    LinearMap.surjective_of_injective (system_injective m)⟩).toContinuousLinearEquiv
public def forcing (A c d : ℝ) (h : Jets m) (i : Fin m) :=
  h i / c^(i.val+1) - A * (d/c)^(i.val+1) * (jet (i.val+1) 0 0).re
public def coeff (A c d : ℝ) (h : Jets m) := (interpolation m).symm (forcing A c d h)
theorem coeff_eq (A c d : ℝ) (h : Jets m) (hc : c ≠ 0) (i : Fin m) :
    A * d^(i.val+1) * (jet (i.val+1) 0 0).re +
      c^(i.val+1) * ∑ j, coeff A c d h j * (jet (i.val+1) (j.val+1) 0).re = h i := by
  have he := congrFun ((interpolation m).apply_symm_apply (forcing A c d h)) i
  change ∑ j, coeff A c d h j * (jet (i.val+1) (j.val+1) 0).re = forcing A c d h i at he
  rw [he,forcing,div_pow]
  field_simp
  ring
public def size (m : ℕ) := ‖(fun i : Fin m => (jet (i.val+1) 0 0).re)‖ + 1
theorem size_ge (m : ℕ) : 1 ≤ size m := le_add_of_nonneg_left (norm_nonneg _)
theorem forcing_bound {A c d : ℝ} (hc : 1 ≤ c) (hd : d ∈ Icc 0 c) (h : Jets m) :
    ‖forcing A c d h‖ ≤ (‖h‖ / c + |A| * (d/c)) * size m := by
  have hp := zero_lt_one.trans_le hc
  have hdc : 0 ≤ d/c := div_nonneg hd.1 hp.le
  have hsmall : d/c ≤ 1 := (div_le_one hp).mpr hd.2
  have hs := size_ge m
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he : ‖(jet (i.val+1) 0 0).re‖ ≤ size m :=
    (norm_le_pi_norm (fun i : Fin m => (jet (i.val+1) 0 0).re) i).trans (le_add_of_nonneg_right zero_le_one)
  have hpow : (d/c)^(i.val+1) ≤ d/c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hdc (pow_le_one₀ hdc hsmall)
  have hpow' : c ≤ c^(i.val+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left hp.le (one_le_pow₀ hc)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg hp.le _),
    Real.norm_of_nonneg (pow_nonneg hdc _),Real.norm_eq_abs A,add_mul]
  refine add_le_add ?_ (mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) he (norm_nonneg _) (by positivity))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hs)
  exact div_le_div₀ (norm_nonneg _) (norm_le_pi_norm h i) hp hpow'
theorem coeff_bound (m : ℕ) : ∃ M ≥ 0, ∀ A c d : ℝ, 1 ≤ c → d ∈ Icc 0 c → ∀ h : Jets m,
    ‖coeff A c d h‖ ≤ M * (‖h‖ / c + |A| * (d/c)) := by
  let L := (interpolation m).symm.toContinuousLinearMap
  refine ⟨‖L‖ * size m,mul_nonneg (norm_nonneg _) (zero_le_one.trans (size_ge m)),?_⟩
  intro A c d hc hd h
  refine (L.le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_left (forcing_bound hc hd h) (norm_nonneg _)).trans_eq (by ring)
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.JetInterpolation
section -- module Hilbert16.Flags.Interpolant
noncomputable section
open Filter Set Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian
variable {m : ℕ}
public def mono (k n : ℕ) (u c : ℝ) (z : ℂ) := (c:ℂ)^k * jet k n (c * (z-u))
theorem analytic_mono (k n : ℕ) (u c : ℝ) (z : ℂ) : AnalyticAt ℂ (mono k n u c) z :=
  analyticAt_const.mul ((analytic k n _).comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
theorem symmetric_mono (k n : ℕ) (u c : ℝ) (z : ℂ) :
    mono k n u c (conj z) = conj (mono k n u c z) := by
  simp [mono,← symmetric]
theorem deriv_mono (k n : ℕ) (u c : ℝ) (z : ℂ) :
    HasDerivAt (mono k n u c) (mono (k+1) n u c z) z := by
  have hd := ((hasDerivAt_id z).sub_const (u:ℂ)).const_mul (c:ℂ)
  exact (((deriv k n _).comp z hd).const_mul ((c:ℂ)^k)).congr_deriv (by
    simp only [mono,pow_succ,id_eq,mul_one]
    ring)
theorem return_mono (k n : ℕ) (u : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => mono k n u c x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x-u) atTop atTop := tendsto_atTop_add_const_right _ (-u) tendsto_id
  simpa [mono,comp_def] using ((returns k n).comp (h.const_mul_atTop hc)).const_mul ((c:ℂ)^k)
theorem bound_mono (k n : ℕ) (D : ℝ) : ∃ M ≥ 0, ∀ u c : ℝ, ∀ z : ℂ,
    |c| * |z.im| ≤ D → ‖mono k n u c z‖ ≤ |c|^k * M := by
  obtain ⟨M,hM,hm⟩ := bounded k n D
  refine ⟨M,hM,fun u c z h => ?_⟩
  rw [mono,norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hm _ (by simpa [abs_mul] using h)) (pow_nonneg (abs_nonneg _) _)
public structure Data (m : ℕ) where
  center : ℝ
  limit : ℝ
  offset : ℝ
  valueRate : ℝ
  jetRate : ℝ
  jets : Jets m
namespace Data
variable (D : Data m)
public def a := coeff D.offset D.jetRate D.valueRate D.jets
public def series (k : ℕ) (z : ℂ) :=
  ∑ i, (D.a i : ℂ) * mono k (i.val+1) D.center D.jetRate z
public def base (k : ℕ) : ℂ := if k = 0 then D.limit else 0
public def path (k : ℕ) (z : ℂ) := D.base k + D.offset * mono k 0 D.center D.valueRate z + D.series k z
theorem analytic (k : ℕ) (z : ℂ) : AnalyticAt ℂ (D.path k) z :=
  (analyticAt_const.add (analyticAt_const.mul (analytic_mono _ _ _ _ z))).add
    (Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analytic_mono _ _ _ _ z))
theorem symmetric (k : ℕ) (z : ℂ) : D.path k (conj z) = conj (D.path k z) := by
  simp [path,base,series,symmetric_mono,apply_ite]
theorem deriv (k : ℕ) (z : ℂ) : HasDerivAt (D.path k) (D.path (k+1) z) z := by
  have hs : HasDerivAt (D.series k) (D.series (k+1) z) z :=
    HasDerivAt.fun_sum fun i _ => (deriv_mono _ _ _ _ z).const_mul (D.a i : ℂ)
  exact ((hasDerivAt_const _ (D.base k)).add ((deriv_mono _ _ _ _ z).const_mul (D.offset:ℂ))).add hs
theorem complexJet (k : ℕ) : iteratedDeriv k (D.path 0) = D.path k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih]; exact funext fun z => (D.deriv k z).deriv
theorem realJet (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (D.path 0 x).re) = fun x : ℝ => (D.path k x).re := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih]; exact funext fun z => (D.deriv k z).real_of_complex.deriv
theorem anchor : D.path 0 D.center = ↑(D.limit + D.offset) := by
  simp [path,base,series,mono,jet,kernel]
theorem prescribed (h : D.jetRate ≠ 0) (i : Fin m) : D.path (i.val+1) D.center = D.jets i := by
  have he := congrArg Complex.ofReal (coeff_eq D.offset D.jetRate D.valueRate D.jets h i)
  have hr (k n) : ((jet k n 0).re : ℂ) = jet k n 0 := real k n 0
  simp only [ofReal_add,ofReal_mul,ofReal_pow,ofReal_sum,hr,Finset.mul_sum] at he
  simpa [path,base,series,a,mono,mul_assoc,mul_left_comm] using he
theorem returns (k : ℕ) (hd : 0 < D.valueRate) (hc : 0 < D.jetRate) :
    Tendsto (fun u : ℝ => D.path k u) atTop (𝓝 (D.base k)) := by
  have hs : Tendsto (fun u : ℝ => D.series k u) atTop (𝓝 0) := by
    have h (i : Fin m) := (return_mono k (i.val+1) D.center hc).const_mul (D.a i : ℂ)
    simpa [series] using tendsto_finsetSum Finset.univ fun i _ => h i
  simpa [path] using (((return_mono k 0 D.center hd).const_mul (D.offset:ℂ)).const_add (D.base k)).add hs
end Data
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.Interpolant
section -- module Hilbert16.Flags.InterpolantBounds
noncomputable section
open Filter Function Set Complex Topology Metric
namespace Hilbert16.Flags.Gaussian
theorem vertical_bound (n : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (u c : ℝ) (z : ℂ),
    |c| * |z.im| ≤ T → ‖mono 0 n u c z - mono 0 n u c z.re‖ ≤ |c| * |z.im| * M := by
  obtain ⟨M,hM,hm⟩ := bound_mono 1 n T
  refine ⟨M,hM,fun u c z h => ?_⟩
  have he : ‖z - (z.re:ℂ)‖ = |z.im| := by
    rw [show z - (z.re:ℂ) = z.im * I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]
    simp
  have hb : ∀ w ∈ closedBall (z.re:ℂ) |z.im|, ‖_root_.deriv (mono 0 n u c) w‖ ≤ |c| * M := by
    intro w hw
    have hi : |w.im| ≤ |z.im| := by
      have hx := (abs_im_le_norm (w-(z.re:ℂ))).trans (by simpa [mem_closedBall,dist_eq_norm] using hw)
      simpa using hx
    rw [(deriv_mono 0 n u c w).deriv]
    simpa using hm u c w ((mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans h)
  have hh := (convex_closedBall (z.re:ℂ) |z.im|).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (analytic_mono 0 n u c w).differentiableAt) hb
    (mem_closedBall_self (abs_nonneg _)) (show z ∈ closedBall (z.re:ℂ) |z.im| by simp [dist_eq_norm,he])
  rwa [he,mul_right_comm] at hh
namespace Data
variable {m : ℕ}
public def cost (D : Data m) := ‖D.jets‖ / D.jetRate + |D.offset| * (D.valueRate / D.jetRate)
theorem series_bound (m k : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (D : Data m) (z : ℂ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |z.im| ≤ T →
    ‖D.series k z‖ ≤ D.cost * D.jetRate^k * M := by
  choose N hN hn using fun i : Fin m => bound_mono k (i.val+1) T
  obtain ⟨C,hC,hc⟩ := coeff_bound m
  refine ⟨C * ∑ i, N i,mul_nonneg hC (Finset.sum_nonneg fun _ _ => hN _),fun D z hj hd hz => ?_⟩
  have hp := zero_le_one.trans hj
  have ha : ‖D.a‖ ≤ C * D.cost := hc _ _ _ hj hd D.jets
  calc
    _ ≤ ∑ i, ‖(D.a i:ℂ) * mono k (i.val+1) D.center D.jetRate z‖ := norm_sum_le _ _
    _ ≤ ∑ i, (C * D.cost) * (D.jetRate^k * N i) := Finset.sum_le_sum fun i _ => by
      have hh := hn i D.center D.jetRate z
      rw [abs_of_nonneg hp] at hh
      rw [norm_mul,norm_real]
      exact mul_le_mul ((norm_le_pi_norm _ i).trans ha) (hh hz) (norm_nonneg _) ((norm_nonneg _).trans ha)
    _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum]; ring
theorem cost_nonneg {D : Data m} (hc : 1 ≤ D.jetRate) (hd : 0 ≤ D.valueRate) : 0 ≤ D.cost := by
  unfold cost
  positivity
theorem jet_bound (m k : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (D : Data m) (z : ℂ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |z.im| ≤ T →
    ‖D.path k z - D.base k‖ ≤ (|D.offset| * D.valueRate^k + D.cost * D.jetRate^k) * M := by
  obtain ⟨M,hM,hm⟩ := bound_mono k 0 T
  obtain ⟨N,hN,hn⟩ := series_bound m k T
  refine ⟨max M N,hM.trans (le_max_left _ _),fun D z hc hd hz => ?_⟩
  have hb := hm D.center D.valueRate z
  rw [abs_of_nonneg hd.1] at hb
  have he := hb ((mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)).trans hz)
  rw [path,add_assoc,add_sub_cancel_left,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (pow_nonneg hd.1 _))) (abs_nonneg _)
  exact (hn D z hc hd hz).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (mul_nonneg (cost_nonneg hc hd.1) (pow_nonneg (zero_le_one.trans hc) _)))
theorem margin (m : ℕ) : ∃ M ≥ 0, ∀ (D : Data m) (z : ℂ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |z.im| ≤ 1 →
    ∃ t ∈ Icc (0:ℝ) 1, ‖D.path 0 z - ↑(D.limit + D.offset*t)‖ ≤ D.cost * M := by
  obtain ⟨M,hM,hm⟩ := vertical_bound 0 1
  obtain ⟨N,hN,hn⟩ := series_bound m 0 1
  refine ⟨M+N,add_nonneg hM hN,fun D z hc hd hz => ?_⟩
  let t := Real.exp (-(D.valueRate*(z.re-D.center))^2)
  have ht : mono 0 0 D.center D.valueRate z.re = t := by simp [mono,jet,kernel,t]
  refine ⟨t,⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩,?_⟩
  have he : D.path 0 z - ↑(D.limit + D.offset*t) =
      D.offset * (mono 0 0 D.center D.valueRate z - mono 0 0 D.center D.valueRate z.re) + D.series 0 z := by
    simp only [ht,path,base,ite_true,ofReal_add,ofReal_mul]
    ring
  rw [he,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simpa using hn D z hc hd hz))
  have hb := hm D.center D.valueRate z
  rw [abs_of_nonneg hd.1] at hb
  have hv : D.valueRate * |z.im| ≤ D.valueRate / D.jetRate := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hd.1
    rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le hc),mul_comm]
    exact hz
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |D.offset| * (D.valueRate * |z.im| * M) :=
      mul_le_mul_of_nonneg_left (hb ((mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)).trans hz)) (abs_nonneg _)
    _ ≤ |D.offset| * (D.valueRate / D.jetRate) * M := by rw [← mul_assoc]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg (norm_nonneg _)
      (zero_le_one.trans hc))) hM
end Data
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.InterpolantBounds
section -- module Hilbert16.Flags.Parity
noncomputable section
open Set Function Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian
public def axis (n : ℕ) (v : ℝ) := kernel n (v*I)
theorem axis_norm (n : ℕ) (v : ℝ) : ‖axis n v‖ = |v|^n * Real.exp (v^2) := by
  simp [axis,kernel,Complex.norm_exp,mul_pow,I_sq,← ofReal_pow]
theorem axis_lower (n : ℕ) (v : ℝ) : |v|^n ≤ ‖axis n v‖ := by
  rw [axis_norm]
  exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _) (Real.one_le_exp (sq_nonneg _))
theorem axis_ne (n : ℕ) {v : ℝ} (hv : v ≠ 0) : axis n v ≠ 0 :=
  norm_pos_iff.mp ((pow_pos (abs_pos.mpr hv) n).trans_le (axis_lower _ _))
@[simp] theorem mono_axis (n : ℕ) (u v : ℝ) : mono 0 n u 1 (point u v) = axis n v := by
  simp [mono,jet,point,axis]
public def weights (n : ℕ) (q : ℝ × ℂ) : ℝ × ℝ :=
  ((q.2 / axis n q.1).re,(q.2 / axis n q.1).im / q.1)
theorem weights_analytic (n : ℕ) {q : ℝ × ℂ} (h : q.1 ≠ 0) : AnalyticAt ℝ (weights n) q := by
  have ha : AnalyticAt ℝ (fun q : ℝ × ℂ => axis n q.1) q :=
    ((analytic 0 n _).restrictScalars (𝕜 := ℝ)).comp
      (((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).mul analyticAt_const)
  have hf := analyticAt_snd.div ha (axis_ne n h)
  exact ((Complex.reCLM.analyticAt _).comp hf).prod (((Complex.imCLM.analyticAt _).comp hf).div analyticAt_fst h)
theorem weights_bound (n : ℕ) {v : ℝ} (hv : v ≠ 0) (hs : |v| ≤ 1) (w : ℂ) :
    ‖weights n (v,w)‖ ≤ ‖w‖ / |v|^(n+1) := by
  have hp := abs_pos.mpr hv
  have h : ‖w / axis n v‖ ≤ ‖w‖ / |v|^n := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hp _) (axis_lower _ _)
  have hb : ‖w‖ / |v|^n ≤ ‖w‖ / |v|^(n+1) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hp _) (by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hs)
  rw [weights,Prod.norm_def,max_le_iff]
  constructor
  · exact (abs_re_le_norm _).trans (h.trans hb)
  simp only [Real.norm_eq_abs,abs_div,pow_succ,← div_div]
  exact div_le_div_of_nonneg_right ((abs_im_le_norm _).trans h) hp.le
theorem weights_error (n k : ℕ) {v C : ℝ} (hv : v ≠ 0) (hs : |v| ≤ 1) {w : ℂ}
    (h : ‖w‖ ≤ C * |v|^(k+(n+1))) : ‖weights n (v,w)‖ ≤ C * |v|^k := by
  refine (weights_bound n hv hs w).trans ((div_le_iff₀ (pow_pos (abs_pos.mpr hv) _)).mpr ?_)
  simpa [pow_add,mul_assoc] using h
public def amend (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :=
  a.1 * mono k n u 1 z + a.2 * mono k (n+1) u 1 z
theorem amend_analytic (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) : AnalyticAt ℂ (amend k n u a) z :=
  (analyticAt_const.mul (analytic_mono _ _ _ _ _)).add (analyticAt_const.mul (analytic_mono _ _ _ _ _))
theorem amend_symmetric (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :
    amend k n u a (conj z) = conj (amend k n u a z) := by simp [amend,symmetric_mono]
theorem amend_deriv (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) (z : ℂ) :
    HasDerivAt (amend k n u a) (amend (k+1) n u a z) z :=
  ((deriv_mono _ _ _ _ _).const_mul (a.1:ℂ)).add ((deriv_mono _ _ _ _ _).const_mul (a.2:ℂ))
theorem amend_returns (k n : ℕ) (u : ℝ) (a : ℝ × ℝ) :
    Tendsto (fun x : ℝ => amend k n u a x) atTop (𝓝 0) := by
  simpa [amend] using ((return_mono k n u zero_lt_one).const_mul (a.1:ℂ)).add
    ((return_mono k (n+1) u zero_lt_one).const_mul (a.2:ℂ))
theorem amend_zero {k n : ℕ} (hk : k < n) (u : ℝ) (a : ℝ × ℝ) : amend k n u a u = 0 := by
  simp [amend,mono,zero_above _ hk,zero_above _ (Nat.lt_succ_of_lt hk)]
theorem amend_value (n : ℕ) (u : ℝ) {v : ℝ} (hv : v ≠ 0) (w : ℂ) :
    amend 0 n u (weights n (v,w)) (point u v) = w := by
  have he : axis (n+1) v = v*I * axis n v := by simp only [axis,kernel,pow_succ']; ring
  simp only [amend,weights,mono_axis,he,← mul_assoc,← ofReal_mul,div_mul_cancel₀ _ hv,← add_mul,re_add_im]
  exact div_mul_cancel₀ _ (axis_ne _ hv)
theorem amend_bound (k n : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (u : ℝ) (a : ℝ × ℝ) (z : ℂ),
    |z.im| ≤ T → ‖amend k n u a z‖ ≤ ‖a‖ * M := by
  obtain ⟨M,hM,hm⟩ := bound_mono k n T
  obtain ⟨N,hN,hn⟩ := bound_mono k (n+1) T
  refine ⟨M+N,add_nonneg hM hN,fun u a z hz => (norm_add_le _ _).trans ?_⟩
  have hh := hm u 1 z (by simpa using hz)
  have hv := hn u 1 z (by simpa using hz)
  simp only [abs_one,one_pow,one_mul] at hh hv
  rw [norm_mul,norm_mul,norm_real,norm_real,mul_add]
  exact add_le_add (mul_le_mul (norm_fst_le _) hh (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le _) hv (norm_nonneg _) (norm_nonneg _))
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.Parity
section -- module Hilbert16.Flags.VerticalTube
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.TrialSegment
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : ℕ → ℝ × X → E)
theorem strip_bound (N : ℕ) (x : X) {r C : ℝ}
    (hs : ∀ j < N,∀ t,|t| ≤ r → HasDerivAt (fun u => H j (u,x)) (H (j+1) (t,x)) t)
    (hd : ∀ t,|t| ≤ r → ‖H N (t,x)‖ ≤ C) (v : ℝ) (hv : |v| ≤ r) :
    ‖H 0 (v,x) - poly H N (v,x)‖ ≤ C*r^N := by
  induction N generalizing H v with
  | zero => simpa only [poly,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] using hd v hv
  | succ n ih =>
    have hr := (abs_nonneg _).trans hv
    have hc := (norm_nonneg _).trans (hd v hv)
    let f := fun u => H 0 (u,x) - poly H (n+1) (u,x)
    have hf (u : ℝ) (hu : u ∈ Icc (-r) r) : HasDerivAt f (next H 0 (u,x) - poly (next H) n (u,x)) u :=
      (hs 0 (Nat.zero_lt_succ _) u (abs_le.mpr hu)).sub (poly_deriv H n (u,x))
    have hb (u : ℝ) (hu : u ∈ Icc (-r) r) : ‖deriv f u‖ ≤ C*r^n := by
      rw [(hf u hu).deriv]
      exact ih (next H) (fun j hj => hs _ (Nat.succ_lt_succ hj)) hd u (abs_le.mpr hu)
    have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hf u hu).differentiableAt) hb
      (show 0 ∈ Icc (-r) r from ⟨neg_nonpos.mpr hr,hr⟩) (abs_le.mp hv)
    rw [show f 0 = 0 from sub_eq_zero.mpr (poly_zero H n x).symm,sub_zero,sub_zero,Real.norm_eq_abs] at h
    rw [pow_succ,← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hc (pow_nonneg hr _)))
end Hilbert16.Flags.TrialSegment
namespace Hilbert16.Flags.Gaussian.Data
open Complex
variable {m : ℕ} (D : Data m)
public def vertical (k : ℕ) (p : ℝ × Unit) := Complex.I^k * D.path k (point D.center p.1)
lemma vertical_deriv (k : ℕ) (v : ℝ) :
    HasDerivAt (fun x => D.vertical k (x,())) (D.vertical (k+1) (v,())) v := by
  have hd := ((D.deriv k _).scomp v (point_deriv D.center v)).const_mul (Complex.I^k)
  simpa only [vertical,pow_succ,mul_assoc,comp_apply,smul_eq_mul] using hd
public def taylor (v : ℝ) := TrialSegment.poly D.vertical (m+1) (v,())
lemma taylor_eq (h : D.jetRate ≠ 0) (v : ℝ) : D.taylor v = (↑(D.limit+D.offset):ℂ) +
    ∑ j : Fin m, TrialSegment.divided (j.val+1) v • (Complex.I^(j.val+1) * (D.jets j:ℂ)) := by
  unfold taylor TrialSegment.poly
  rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp [vertical,point,TrialSegment.divided,D.anchor,D.prescribed h]
theorem taylor_bound (m : ℕ) (T : ℝ) : ∃ M ≥ 0,∀ (D : Data m) (v : ℝ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |v| ≤ T →
    ‖D.path 0 (point D.center v) - D.taylor v‖ ≤
      (|D.offset| * D.valueRate^(m+1) + D.cost * D.jetRate^(m+1)) * M * |v|^(m+1) := by
  obtain ⟨M,hM,hm⟩ := jet_bound m (m+1) T
  refine ⟨M,hM,fun D v hc hd hv => ?_⟩
  have ht (t : ℝ) (hh : |t| ≤ |v|) : ‖D.vertical (m+1) (t,())‖ ≤
      (|D.offset| * D.valueRate^(m+1) + D.cost * D.jetRate^(m+1)) * M := by
    rw [vertical,norm_mul,norm_pow,norm_I,one_pow,one_mul]
    have h := hm D (point D.center t) hc hd (by
      simpa only [point_im] using (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc)).trans hv)
    simpa only [base,Nat.add_one_ne_zero,ite_false,sub_zero] using h
  have h := TrialSegment.strip_bound D.vertical (m+1) () (fun j _ t _ => D.vertical_deriv j t) ht v le_rfl
  simpa only [vertical,pow_zero,one_mul,taylor] using h
end Hilbert16.Flags.Gaussian.Data
end
end -- module Hilbert16.Flags.VerticalTube
section -- module Hilbert16.Flags.AdjustedTest
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian
public structure Adjusted (n : ℕ) extends Data (n+2) where
  height : ℝ
  target : ℂ
namespace Adjusted
variable {n : ℕ} (P : Adjusted n)
public def change := weights (n+1) (P.height,P.target - P.toData.path 0 (point P.center P.height))
public def line (k : ℕ) := P.toData.path k + amend k (n+1) P.center P.change
theorem analytic (k : ℕ) (z : ℂ) : AnalyticAt ℂ (P.line k) z :=
  (P.toData.analytic k z).add (amend_analytic _ _ _ _ _)
theorem symmetric (k : ℕ) (z : ℂ) : P.line k (conj z) = conj (P.line k z) := by
  simp only [line,Pi.add_apply,Data.symmetric,amend_symmetric,map_add]
theorem deriv (k : ℕ) (z : ℂ) : HasDerivAt (P.line k) (P.line (k+1) z) z :=
  (P.toData.deriv k z).add (amend_deriv _ _ _ _ _)
theorem complexJet (k : ℕ) : iteratedDeriv k (P.line 0) = P.line k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih];exact funext fun z => (P.deriv k z).deriv
theorem realJet (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (P.line 0 x).re) = fun x : ℝ => (P.line k x).re := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih];exact funext fun z => (P.deriv k z).real_of_complex.deriv
theorem matched (k : ℕ) (hk : k ≤ n) : P.line k P.center = P.toData.path k P.center := by
  rw [line,Pi.add_apply,amend_zero (Nat.lt_succ_of_le hk),add_zero]
theorem anchor : P.line 0 P.center = ↑(P.limit+P.offset) :=
  (P.matched _ (Nat.zero_le _)).trans P.toData.anchor
theorem prescribed (hc : P.jetRate ≠ 0) (k : Fin n) :
    P.line (k.val+1) P.center = P.jets (k.castAdd 2) :=
  (P.matched _ k.isLt).trans (P.toData.prescribed hc (k.castAdd 2))
theorem returns (k : ℕ) (hd : 0 < P.valueRate) (hc : 0 < P.jetRate) :
    Tendsto (fun u : ℝ => P.line k u) atTop (𝓝 (P.toData.base k)) := by
  simpa only [line,Pi.add_apply,add_zero] using
    (P.toData.returns k hd hc).add (amend_returns k (n+1) P.center P.change)
public def precise (C : ℝ) := ‖P.target-P.toData.taylor P.height‖ ≤ C*|P.height|^(n+3)
theorem hits {C : ℝ} (h : P.precise C) : P.line 0 (point P.center P.height) = P.target := by
  by_cases hv : P.height = 0
  · have ht := h
    rw [precise,hv,abs_zero,zero_pow (by omega),mul_zero,norm_le_zero_iff,sub_eq_zero,Data.taylor,
      TrialSegment.poly_zero] at ht
    rw [ht,hv]
    simpa [point,Data.vertical] using P.matched 0 (Nat.zero_le _)
  rw [line,Pi.add_apply,change,amend_value _ _ hv]
  exact add_sub_cancel _ _
lemma change_zero (h : P.height = 0) : P.change = 0 := by
  simp [change,weights,h,axis,kernel]
theorem change_bound (n : ℕ) : ∃ M ≥ 0,∀ (P : Adjusted n) (C : ℝ),P.precise C →
    1 ≤ P.jetRate → P.valueRate ∈ Icc 0 P.jetRate → P.jetRate * |P.height| ≤ 1 →
    ‖P.change‖ ≤ (C + (|P.offset| * P.valueRate^(n+3) + P.toData.cost * P.jetRate^(n+3)) * M)*|P.height| := by
  obtain ⟨M,hM,hm⟩ := Data.taylor_bound (n+2) 1
  refine ⟨M,hM,fun P C ht hc hd hv => ?_⟩
  by_cases hz : P.height = 0
  · rw [P.change_zero hz,norm_zero,hz,abs_zero,mul_zero]
  let v := P.height
  let A := C + (|P.offset| * P.valueRate^(n+3) + P.toData.cost * P.jetRate^(n+3)) * M
  have hb := hm P.toData v hc hd hv
  have he : ‖P.target - P.toData.path 0 (point P.center v)‖ ≤ A * |v|^(1+(n+1+1)) := by
    rw [show 1+(n+1+1)=n+3 by omega,show A=_+_ from rfl,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P.toData.taylor v) _).trans (add_le_add ht ?_)
    rwa [norm_sub_rev]
  have h₁ := (le_mul_of_one_le_left (abs_nonneg P.height) hc).trans hv
  simpa only [pow_one,change,v,A] using weights_error (n+1) 1 hz h₁ he
end Adjusted
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.AdjustedTest
section -- module Hilbert16.Flags.TrialMargin
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Adjusted
variable {n : ℕ} {P : Adjusted n} {c J C : ℝ}
public structure Bounded (P : Adjusted n) (c J C : ℝ) : Prop where
  accurate : P.precise C
  fixed : P.jetRate = c
  fast : 1 ≤ c
  slow : P.valueRate ∈ Ioc 0 1
  limit : |P.limit| ≤ J
  value : |P.offset| ≤ J
  jets : ‖P.jets‖ ≤ J
  narrow : c * |P.height| ≤ 1
namespace Bounded
variable (h : P.Bounded c J C)
include h
lemma rates : P.valueRate ∈ Icc 0 P.jetRate := ⟨h.slow.1.le,h.slow.2.trans (h.fixed.symm ▸ h.fast)⟩
lemma positive : 0 < c := zero_lt_one.trans_le h.fast
lemma nonneg : 0 ≤ J := (abs_nonneg _).trans h.limit
lemma cost : P.toData.cost ≤ 2*J/c := by
  rw [Data.cost,h.fixed,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ h.positive.le
  have ht := (mul_le_of_le_one_right (abs_nonneg P.offset) h.slow.2).trans h.value
  linarith only [ht,h.jets]
lemma data_bound (k : ℕ) : |P.offset| * P.valueRate^k + P.toData.cost * P.jetRate^k ≤ J + (2*J/c)*c^k := by
  rw [h.fixed]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right h.cost (pow_nonneg h.positive.le _))
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.slow.1.le h.slow.2)).trans h.value
end Bounded
lemma bound_change (n : ℕ) (c J C : ℝ) :
    ∃ M ≥ 0,∀ P : Adjusted n,P.Bounded c J C → ‖P.change‖ ≤ M*|P.height| := by
  obtain ⟨M,hM,hm⟩ := change_bound n
  let T := C+(J+2*J/c*c^(n+3))*M
  refine ⟨max T 0,le_max_right _ _,fun P h => ?_⟩
  have ht := hm P C h.accurate (h.fixed.symm ▸ h.fast) h.rates (h.fixed.symm ▸ h.narrow)
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (h.data_bound _) hM) C).trans (le_max_left _ _)
theorem bound_jet (n k : ℕ) (c J C : ℝ) :
    ∃ M ≥ 0,∀ P : Adjusted n,P.Bounded c J C → ∀ z : ℂ,|z.im| ≤ 1 → ‖P.line k z‖ ≤ M := by
  obtain ⟨K,hK,hk⟩ := bound_change n c J C
  obtain ⟨M,hM,hm⟩ := Data.jet_bound (n+2) k c
  obtain ⟨N,hN,hn⟩ := amend_bound k (n+1) 1
  let T := (J+2*J/c*c^k)*M + J + K*N
  refine ⟨max T 0,le_max_right _ _,fun P h z hz => le_trans ?_ (le_max_left _ _)⟩
  have hb : ‖P.toData.base k‖ ≤ J := by
    unfold Data.base
    split
    · simpa using h.limit
    simpa using h.nonneg
  have hp : P.jetRate * |z.im| ≤ c := h.fixed.symm ▸ mul_le_of_le_one_right h.positive.le hz
  have ht := hm P.toData z (h.fixed.symm ▸ h.fast) h.rates hp
  have hu := (le_mul_of_one_le_left (abs_nonneg _) h.fast).trans h.narrow
  have he := (hk _ h).trans (mul_le_of_le_one_right hK hu)
  have ha := (hn P.center P.change z hz).trans (mul_le_mul_of_nonneg_right he hN)
  refine (norm_add_le _ _).trans (add_le_add ?_ ha)
  have hs := ht.trans (mul_le_mul_of_nonneg_right (h.data_bound k) hM)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hs hb)
theorem uniform_margin (n : ℕ) (J C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ c ≥ 1,∃ δ > 0,c*δ ≤ 1 ∧ ∀ P : Adjusted n,P.Bounded c J C → |P.height| ≤ δ →
      ∀ z : ℂ,|z.im| ≤ δ → ∃ t ∈ Icc (0:ℝ) 1,‖P.line 0 z - ↑(P.limit+P.offset*t)‖ ≤ ε := by
  obtain ⟨M,hM,hm⟩ := Data.margin (n+2)
  let c := max 1 (4*J*M/ε)
  have hc : 1 ≤ c := le_max_left _ _
  have hp : 0 < c := zero_lt_one.trans_le hc
  have hs : 2*J/c*M ≤ ε/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    have hf := (div_le_iff₀ he).mp (le_max_right 1 (4*J*M/ε))
    change 4*J*M ≤ c*ε at hf
    linarith
  obtain ⟨K,hK,hk⟩ := bound_change n c J C
  obtain ⟨N,hN,hn⟩ := amend_bound 0 (n+1) 1
  let δ := min (1/c) (ε/2/(K*N+1))
  have hd : 0 < δ := by unfold δ;positivity
  have hv : c*δ ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ hp).mp (min_le_left _ _)
  have hq : δ ≤ 1 := (le_mul_of_one_le_left hd.le hc).trans hv
  have ht : K*δ*N ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < K*N+1)).mp (min_le_right (1/c) (ε/2/(K*N+1)))
    change δ*(K*N+1) ≤ ε/2 at hh
    linarith
  refine ⟨c,hc,δ,hd,hv,fun P h hh z hz => ?_⟩
  have hw : P.jetRate * |z.im| ≤ 1 := by rw [h.fixed];exact (mul_le_mul_of_nonneg_left hz hp.le).trans hv
  obtain ⟨t,hu,hr⟩ := hm P.toData z (h.fixed.symm ▸ hc) h.rates hw
  refine ⟨t,hu,?_⟩
  have ha := (hr.trans (mul_le_mul_of_nonneg_right h.cost hM)).trans hs
  have hb := (hk P h).trans (mul_le_mul_of_nonneg_left hh hK)
  have hd := ((hn P.center P.change z (hz.trans hq)).trans (mul_le_mul_of_nonneg_right hb hN)).trans ht
  rw [line,Pi.add_apply,add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add ha hd).trans_eq (add_halves ε))
end Hilbert16.Flags.Gaussian.Adjusted
end
end -- module Hilbert16.Flags.TrialMargin
section -- module Hilbert16.Flags.ShrinkingTest
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Gaussian.Adjusted
variable {β : Type} {m : Filter β} {n : ℕ} {P : β → Adjusted n} {b c C : ℝ}
public structure Shrinking (P : β → Adjusted n) (b c C : ℝ) (m : Filter β) : Prop where
  fast : 1 ≤ c
  fixed : ∀ᶠ x in m,(P x).jetRate = c ∧ (P x).valueRate ∈ Ioc 0 1 ∧ (P x).limit = b
  accurate : ∀ᶠ x in m,(P x).precise C
  height : Tendsto (fun x => (P x).height) m (𝓝 0)
  value : Tendsto (fun x => (P x).offset) m (𝓝 0)
  jets : Tendsto (fun x => (P x).jets) m (𝓝 0)
namespace Shrinking
variable (h : Shrinking P b c C m)
include h
lemma bounded : ∀ᶠ x in m,(P x).Bounded c (|b|+1) C := by
  have hs := h.height.abs.const_mul c
  simp only [abs_zero,mul_zero] at hs
  have he : 0 < |b|+1 := by positivity
  have ht := h.value.abs
  have hu := h.jets.norm
  rw [abs_zero] at ht
  rw [norm_zero] at hu
  filter_upwards [h.fixed,h.accurate,hs.eventually_le_const one_pos,ht.eventually_le_const he,hu.eventually_le_const he] with x hx ha hd ht hu
  exact ⟨ha,hx.1,h.fast,hx.2.1,by rw [hx.2.2]; exact le_add_of_nonneg_right zero_le_one,ht,hu,hd⟩
lemma travel : Tendsto (fun x => (P x).toData.cost) m (𝓝 0) := by
  have ht := (h.jets.norm.add h.value.abs).div_const c
  simp only [norm_zero,abs_zero,add_zero,zero_div] at ht
  refine squeeze_zero' (h.bounded.mono fun _ hx => Data.cost_nonneg (hx.fixed.symm ▸ hx.fast) hx.slow.1.le) ?_ ht
  filter_upwards [h.bounded] with x hx
  rw [Data.cost,hx.fixed,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hx.slow.2) _) hx.positive.le
theorem tube (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 → ‖(P x).line k z - (if k = 0 then (b:ℂ) else 0)‖ < ε := by
  obtain ⟨M,hM,hm⟩ := Data.jet_bound (n+2) k c
  obtain ⟨K,hK,hk⟩ := bound_change n c (|b|+1) C
  obtain ⟨N,hN,hn⟩ := amend_bound k (n+1) 1
  have ht := ((h.value.abs.add (h.travel.mul_const (c^k))).mul_const M).add ((h.height.abs.const_mul K).mul_const N)
  simp only [abs_zero,mul_zero,zero_mul,add_zero] at ht
  filter_upwards [h.fixed,h.bounded,ht.eventually_lt_const he] with x hx hd ht z hz
  let Q := P x
  have hp : Q.jetRate * |z.im| ≤ c := by rw [hd.fixed];exact mul_le_of_le_one_right hd.positive.le hz
  have hv := hm Q.toData z (hd.fixed.symm ▸ hd.fast) hd.rates hp
  have h₁ : ‖Q.toData.path k z - Q.toData.base k‖ ≤ (|Q.offset| + Q.toData.cost * c^k)*M := by
    refine hv.trans ?_
    rw [hd.fixed]
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hd.slow.1.le hd.slow.2)) _) hM
  have h₂ := (hn Q.center Q.change z hz).trans (mul_le_mul_of_nonneg_right (hk Q hd) hN)
  rw [← hx.2.2]
  change ‖Q.line k z - Q.toData.base k‖ < ε
  rw [line,Pi.add_apply,add_sub_right_comm]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_lt ht
end Shrinking
end Hilbert16.Flags.Gaussian.Adjusted
end
end -- module Hilbert16.Flags.ShrinkingTest
section -- module Hilbert16.Flags.TestRequest
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian
open Complexify
variable {ι : Type} [Fintype ι] {n : ℕ}
public structure Request (ι : Type) (n : ℕ) where
  place : ℂ
  target : ι → ℂ
  center : ι → ℝ
  jets : Fin (n+2) → ι → ℝ
namespace Request
variable (Q : Request ι n) (y : ι → ℝ) (c : ℝ)
public def taylor (i : ι) := (Q.center i : ℂ) + ∑ j : Fin (n+2),
  TrialSegment.divided (j.val+1) Q.place.im • (Complex.I^(j.val+1) * (Q.jets j i : ℂ))
public def close (C : ℝ) := ‖Q.target-Q.taylor‖ ≤ C*|Q.place.im|^(n+3)
public def scalar (i : ι) : Adjusted n where
  center := Q.place.re
  limit := y i
  offset := Q.center i - y i
  jetRate := c
  valueRate := 1
  jets j := Q.jets j i
  height := Q.place.im
  target := Q.target i
public def path (k : ℕ) (z : ℂ) (i : ι) := (Q.scalar y c i).line k z
lemma accurate {C : ℝ} (hc : c ≠ 0) (h : Q.close C) (i : ι) : (Q.scalar y c i).precise C := by
  rw [Adjusted.precise,(Q.scalar y c i).toData.taylor_eq hc]
  simp only [scalar,add_sub_cancel]
  exact (norm_le_pi_norm (Q.target-Q.taylor) i).trans h
theorem analytic (k : ℕ) (z : ℂ) : AnalyticAt ℂ (Q.path y c k) z :=
  AnalyticAt.pi fun i => (Q.scalar y c i).analytic k z
omit [Fintype ι] in
theorem deriv (k : ℕ) (z : ℂ) : HasDerivAt (Q.path y c k) (Q.path y c (k+1) z) z :=
  hasDerivAt_pi.mpr fun i => (Q.scalar y c i).deriv k z
omit [Fintype ι] in
lemma symmetric (k : ℕ) (z : ℂ) : Q.path y c k (conj z) = conj ∘ Q.path y c k z :=
  funext fun i => (Q.scalar y c i).symmetric k z
omit [Fintype ι] in
lemma first : Q.path y c 0 Q.place.re = lift Q.center := by
  funext i
  simpa only [path,scalar,Complexify.lift,add_sub_cancel] using (Q.scalar y c i).anchor
omit [Fintype ι] in
lemma jet (hc : c ≠ 0) (k : Fin n) : Q.path y c (k.val+1) Q.place.re = lift (Q.jets (k.castAdd 2)) :=
  funext fun i => (Q.scalar y c i).prescribed hc k
omit [Fintype ι] in
theorem speed (hc : c ≠ 0) (hn : 0 < n) : HasDerivAt (Q.path y c 0) (lift (Q.jets 0)) (↑Q.place.re:ℂ) := by
  have he : Q.path y c 1 Q.place.re = lift (Q.jets 0) := Q.jet y c hc ⟨0,hn⟩
  rw [← he]
  exact Q.deriv y c 0 _
theorem hits {C : ℝ} (hc : c ≠ 0) (h : Q.close C) : Q.path y c 0 Q.place = Q.target := by
  funext i
  have ht := (Q.scalar y c i).hits (Q.accurate y c hc h i)
  change (Q.scalar y c i).line 0 (point Q.place.re Q.place.im) = Q.target i at ht
  rwa [point,Complex.re_add_im] at ht
end Request
end Hilbert16.Flags.Gaussian
end
end -- module Hilbert16.Flags.TestRequest
section -- module Hilbert16.Flags.RecedingRequest
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι β : Type} [Fintype ι] {n : ℕ} {m : Filter β}
  {Q : β → Request ι n} {y : ι → ℝ} {C : ℝ}
public structure Receding (Q : β → Request ι n) (y : ι → ℝ) (C : ℝ) (m : Filter β) : Prop where
  value : Tendsto (fun x => (Q x).center) m (𝓝 y)
  jets : Tendsto (fun x => (Q x).jets) m (𝓝 0)
  height : Tendsto (fun x => (Q x).place.im) m (𝓝 0)
  accurate : ∀ᶠ x in m,(Q x).close C
namespace Receding
variable (h : Receding Q y C m)
include h
lemma scalar (i : ι) : Adjusted.Shrinking (fun x => (Q x).scalar y 1 i) (y i) 1 C m := by
  refine ⟨le_rfl,.of_forall fun _ => ⟨rfl,⟨zero_lt_one,le_rfl⟩,rfl⟩,h.accurate.mono fun x hx =>
    (Q x).accurate y 1 one_ne_zero hx i,h.height,?_,?_⟩
  · have ht := (tendsto_pi_nhds.mp h.value i).sub_const (y i)
    rw [sub_self] at ht
    exact ht
  exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.jets j) i
theorem uniform (k : ℕ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 →
    ‖(Q x).path y 1 k z - (if k = 0 then lift y else 0)‖ < ε := by
  filter_upwards [eventually_all.mpr fun i => (h.scalar i).tube k he] with x hx z hz
  refine (pi_norm_lt_iff he).mpr fun i => ?_
  simpa only [path,Pi.sub_apply,ite_apply,Pi.zero_apply,Complexify.lift] using hx i z hz
theorem in_strip {S : Set (ι → ℂ)} (hs : S ∈ 𝓝 (lift y)) :
    ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 → (Q x).path y 1 0 z ∈ S := by
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [h.uniform 0 he] with x hx z hz
  exact hε (by simpa only [Metric.mem_ball,dist_eq_norm,ite_true] using hx z hz)
lemma bounded_speed : ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 → ‖(Q x).path y 1 1 z‖ ≤ 1 := by
  filter_upwards [h.uniform 1 one_pos] with x hx z hz
  simpa only [Nat.one_ne_zero,ite_false,sub_zero] using (hx z hz).le
end Receding
end Hilbert16.Flags.Gaussian.Request
end
end -- module Hilbert16.Flags.RecedingRequest
section -- module Hilbert16.Flags.Journey.Horizon
noncomputable section
open Function Filter Set Topology Asymptotics Complex
namespace Hilbert16.Flags.Layout
variable {α β : Type} {l : Filter α} {m : Filter β}
  {f : Frame α} {n : ℕ} (L : Layout f l n)
public structure Horizon (m : Filter β) where
  a : β → α
  B : β → ℝ
  limit : ℝ
  upper : ∀ᶠ x in m, B x ≤ limit
  far : L.Approach m a (-B)
namespace Horizon
variable {L} (H : L.Horizon m) {i : Fin (n+1)} {M : ℝ}
public def fixed {a : α} (ha : L.FixedAnchor a) : L.Horizon (atBot : Filter ℝ) where
  a := fun _ => a
  B := id
  limit := 0
  upper := eventually_le_atBot 0
  far := .inr ⟨a,ha,.rfl,tendsto_neg_atBot_atTop⟩
public def bump (d : ℝ) : L.Horizon m where
  a := H.a
  B := fun x => H.B x + d
  limit := H.limit + d
  upper := H.upper.mono fun _ hx => add_le_add_left hx d
  far := H.far.forward (C := d) (.of_forall fun x => by
    change -H.B x - d ≤ -(H.B x + d)
    linarith)
public abbrev Packet (M : ℝ) := Σ x : β, {b // L.Holo (H.B x) M b} × Ici (-(H.B x))
public abbrev packets (M : ℝ) : Filter (H.Packet M) := comap Sigma.fst m
theorem packets_iff {P : H.Packet M → Prop} :
    (∀ᶠ p in H.packets M, P p) ↔
      ∀ᶠ x in m, ∀ b (h : L.Holo (H.B x) M b) u (hu : -H.B x ≤ u), P ⟨x,⟨b,h⟩,⟨u,hu⟩⟩ := by
  rw [packets, eventually_comap]
  constructor
  · exact fun h => h.mono fun x hx b hb u hu => hx ⟨x,⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  intro h
  filter_upwards [h] with x hx
  rintro ⟨a',⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  exact hx b hb u hu
public def forward (M : ℝ) : L.Ray (H.packets M) where
  anchor p := H.a p.1
  height p := p.2.2.1
  far := (H.far.comp tendsto_comap).forward (C := 0) (.of_forall fun p => by
    change -H.B p.1 - 0 ≤ p.2.2.1
    rw [sub_zero]
    exact p.2.2.2)
  backstep := H.limit
  lower := by
    filter_upwards [(tendsto_comap : Tendsto Sigma.fst (H.packets M) m).eventually H.upper] with p hp
    exact (neg_le_neg hp).trans p.2.2.2
  test p := p.2.1.1
  real p := p.2.1.2.real (real_mem_window p.2.2.2)
  bounded i hi := by
    refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
    rw [norm_one, mul_one]
    exact (abs_re_le_norm _).trans (p.2.1.2.bounded _ (real_mem_window p.2.2.2) i hi)
theorem forward_smooth (M : ℝ) : (H.forward M).Smooth := by
  let R := H.forward M
  have hd : ∀ p : H.Packet M, ∀ i, L.dep i →
      HasDerivAt (R.bgFn i p) (deriv (R.test p i) (R.height p)).re (R.height p) :=
    fun p i hi => (p.2.1.2.analytic _ (real_mem_window p.2.2.2) i hi).differentiableAt.hasDerivAt.real_of_complex
  refine ⟨Eventually.of_forall fun p => ?_,
    Eventually.of_forall fun p i hi => (hd _ _ hi).differentiableAt, fun i hi => ?_⟩
  · have hu : -H.B p.1-1 < R.height p := (real_mem_window p.2.2.2).1
    exact (eventually_gt_nhds hu).mono fun u hu => p.2.1.2.real (by simpa [window] using hu)
  refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
  rw [Ray.bgD, (hd p i hi).deriv, norm_one, mul_one]
  exact (abs_re_le_norm _).trans (p.2.1.2.rate _ (real_mem_window p.2.2.2) i hi)
theorem forward_window [l.NeBot] {w : H.Packet M → ℝ}
    (hw : Width (H.packets M) w ((H.forward M).D i)) :
    ∀ᶠ p in slab (H.packets M) w, point ((H.forward M).height p.1) p.2 ∈ window (H.B p.1.1) := by
  have hh := hw.zero ((H.forward_smooth M).D_grows i)
  filter_upwards [slab_width, slab_fst.eventually (hh.eventually (gt_mem_nhds one_pos))]
    with p hp hw
  rw [window, mem_ofPred_eq, point_re, point_im]
  exact ⟨(real_mem_window p.1.2.2.2).1,hp.trans_lt hw⟩
theorem forward_controlled [l.NeBot] {w : H.Packet M → ℝ}
    (hw : Width (H.packets M) w ((H.forward M).D i)) :
    (H.forward M).Controlled w i := by
  let R := H.forward M
  have hh : ∀ᶠ p in slab (H.packets M) w, ∀ j, L.dep j →
      DifferentiableAt ℝ (R.B j p.1) p.2 ∧ ‖slope (R.B j) p‖ ≤ M := by
    filter_upwards [H.forward_window hw] with p hp j hj
    have hd := hasDerivAt_point (p.1.2.1.2.analytic _ hp j hj).differentiableAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show slope (R.B j) p = _ from hd.deriv, norm_mul, norm_I, one_mul]
    exact p.1.2.1.2.rate _ hp j hj
  refine ⟨fun j _ hj => hh.mono fun _ hp => (hp j hj).1, fun j _ hj => IsBigO.of_bound M ?_⟩
  filter_upwards [hh] with p hp
  rw [norm_one, mul_one]
  exact (hp j hj).2
/-- Uniformly along the forward ray and in the tests. -/
theorem holomorphic_strip [l.NeBot] (M C : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in m, let a := H.a x; let B := H.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ v, |v| ≤ C / L.rate a b i u →
      point u v ∈ window B ∧ 0 < (L.path a b i (point u v)).re ∧
        ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) (point u v) := by
  let R := H.forward M
  have h := H.forward_smooth M
  have hw := h.width C i
  have hb := H.forward_controlled hw
  have hs := H.forward_window hw
  have ha := h.analytic_slab hw hb (hs.mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hp := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  have hh := H.packets_iff.mp (slab_iff.mp (hs.and (hp.and ha)))
  filter_upwards [hh] with x ha a B b hb u hu v hv
  obtain ⟨hs,hp,ha⟩ := ha b hb u hu v hv
  exact ⟨hs,zero_lt_one.trans_le hp.1,ha⟩
theorem holomorphic_sides [l.NeBot] (M : ℝ) {C A ε : ℝ} (hc : Real.pi/2 < C)
    (ha : 0 ≤ A) (he : 0 < ε) (U : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in m, let a := H.a x; let B := H.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ K ∈ Icc 2 U,
      SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε := by
  have h := H.forward_smooth M
  exact H.packets_iff.mp (h.side_segment hc (H.forward_controlled (h.width C i)) he ha U)
end Horizon
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Journey.Horizon
section -- module Hilbert16.Flags.Journey.Estimates
noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {M : ℝ}
theorem forward_bounds {w : E.Packet M → ℝ}
    (S : (E.forward M).Slice w q) (m : ℕ) (hw : Width (E.packets M) w ((E.forward M).D i)) :
    S.Bounds m i := by
  have h := E.forward_smooth M
  refine S.bounds h i hw (E.forward_controlled hw) (fun j _ hj => ?_)
  exact S.holo_at (B:=fun p => E.B p.1) (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
    (hw.zero (h.D_grows i)) hj m
variable (M) (C : ℝ) (k : ℕ)
theorem forward_rates :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ i,
      PointRate (L.realPath a b i) u ∧ ∀ j < i, PointRate (L.realPath a b i - L.realPath a b j) u := by
  let R := E.forward M
  have h := E.forward_smooth M
  have hb (i : Fin (n+1)) : R.horizontal.Bounds 2 i :=
    E.forward_bounds R.horizontal 2 (zero_width _ _)
  have hp : ∀ᶠ p in E.packets M, ∀ i, PointRate (R.realFn i p) (R.height p) ∧
      ∀ j < i, PointRate (R.realFn i p - R.realFn j p) (R.height p) := by
    refine eventually_all.mpr fun i => ((hb i).real_value h).and (eventually_all.mpr fun j => ?_)
    by_cases hj : j < i
    · exact ((hb i).real_gap h hj (hb j)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ he => (hj he).elim
  exact E.packets_iff.mp hp
theorem forward_adjacent_eight (h0 : i ≠ 0) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u →
      L.rate a b i u - L.rate a b (prev i) u ≤
        8 * (L.realPath a b i u - L.realPath a b (prev i) u) * L.rate a b (prev i) u :=
  E.packets_iff.mp ((E.forward_smooth M).adjacent_eight h0)
theorem forward_estimate (hi : i ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b →
      ∀ s ∈ L.angularStrip a b r B C,
        Estimate (L.path a b i) s (L.realPath a b i s.re) (L.rate a b i s.re) k K ε := by
  let R := E.forward M
  have h := E.forward_smooth M
  let w := R.strip r C
  have hw : Width (E.packets M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := E.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((E.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hd := (h.angular _ hw hb).value
  have hj := (E.forward_bounds (R.vertical w) k hw).value
  rw [R.vertical_path] at hj
  obtain ⟨K,hK,he⟩ := estimate (f := R.pathAt i) (t := R.height) hw (h.rates i).logRate
    (ha.mono fun _ ha => ha i le_rfl) hd hj
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [E.packets_iff.mp (slab_iff.mp (he ε hε))] with x ha a B b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change Estimate (L.path a b i) (point s.re s.im) _ _ _ _ _ at hh
  rwa [point_re_im] at hh
theorem forward_scale_estimate (hi : i ≤ r) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ s ∈ L.angularStrip a b r B C,
      ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) s‖ ≤ Real.exp (2*L.realPath a b i s.re) := by
  let R := E.forward M
  have h := E.forward_smooth M
  let w := R.strip r C
  have hw : Width (E.packets M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := E.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((E.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have he := (R.vertical w).exp_bound h hw hb (E.forward_bounds (R.vertical w) k hw)
  have hh := (he.small ((R.Z_grows i).comp (R.vertical w).tends) one_pos le_rfl).bound one_pos
  rw [R.vertical_path] at hh
  have hd : ∀ᶠ p in slab (E.packets M) w,
      ‖iteratedDeriv k (Complex.exp ∘ R.pathAt i p.1) (point (R.height p.1) p.2)‖ ≤
        Real.exp (2 * R.F i p.1) := by
    filter_upwards [ha,hh] with p ha hh
    change ‖iteratedDeriv k ((Complex.exp ∘ R.pathAt i p.1) ∘ point (R.height p.1)) p.2‖ ≤
      1 * ‖Real.exp (R.F i p.1)^(1+1:ℝ)‖ at hh
    have hc : AnalyticAt ℂ (Complex.exp ∘ R.pathAt i p.1) (point (R.height p.1) p.2) :=
      (ha i le_rfl).cexp
    rw [iteratedDeriv_line (point_deriv _) hc,norm_mul,norm_pow,norm_I,one_pow,one_mul,
      one_mul,one_add_one_eq_two,Real.rpow_two,pow_two,← Real.exp_add,← two_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hh
    exact hh
  filter_upwards [E.packets_iff.mp (slab_iff.mp hd)] with x ha a B b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) (point s.re s.im)‖ ≤ _ at hh
  rwa [point_re_im] at hh
end Hilbert16.Flags.Layout.Horizon
end
end -- module Hilbert16.Flags.Journey.Estimates
section -- module Hilbert16.Flags.Journey.Band
noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {C A W ε : ℝ}
theorem fixed_growth (M : ℝ) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ i,
      Tendsto (L.realPath a b i) atTop atTop ∧ Tendsto (L.rate a b i) atTop atTop ∧
        ∀ j < i, Tendsto (L.realPath a b i - L.realPath a b j) atTop atTop := by
  filter_upwards [E.forward_rates M] with x ha a B b hb i
  have hi := fun u hu => (ha b hb u hu i).1
  exact ⟨PointRate.grows hi,PointRate.rate_grows hi,
    fun j hj => PointRate.grows (fun u hu => (ha b hb u hu i).2 j hj)⟩
theorem holomorphic_geometry (i : Fin (n+1)) (M U : ℝ)
    (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, L.Geometry a b i B C A K ε := by
  filter_upwards [(E.bump 1).holomorphic_strip M C i, (E.bump 1).holomorphic_sides M hc ha he U i]
    with x hstrip hside a B b hb K hk
  exact ⟨fun u hu => hside b hb u hu K hk,
    fun u hu v hv => (hstrip b hb u hu v hv).2,
    fun u hu v hv => hb.symmetric _ (hstrip b hb u hu v hv).1⟩
theorem forward_band_geometry (i : Fin (n+1)) (M U : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ m : ℕ, L.pathBandGeometry a b i B A K m := by
  let R := (E.bump 1).forward M
  let w := R.strip i 2
  have h := (E.bump 1).forward_smooth M
  have hw := h.width 2 i
  have hb := (E.bump 1).forward_controlled hw
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hseg := (E.bump 1).packets_iff.mp (h.side_interval hb ha U)
  have he := (h.angular i hw hb).value
  have hsize := (E.bump 1).packets_iff.mp (slab_iff.mp ((he.norm_bounds (R.grows i).1 hw 4).and
    ((he.real_error hw).eventually (lt_mem_nhds neg_one_lt_zero))))
  have hu : ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U,
      (sample (R.side i A K) p).re ≤ Real.exp (sample (R.P i) p).re := by
    filter_upwards [h.later_sum_nonneg hw hb,h.correction_buffer hw hb U] with p hl hc K hk
    have hm := (hc K hk).1.le.trans (hc K hk).2
    have he : R.realZ i p ≤ Real.exp (sample (R.P i) p).re := by
      rw [R.realZ_eq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)).trans_eq (Complex.norm_exp _)
    rw [R.side_re,R.later_re]
    exact ((sub_le_self _ hm).trans (sub_le_self _ (mul_nonneg ha hl))).trans he
  have hupper := (E.bump 1).packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hu))
  filter_upwards [E.holomorphic_geometry i M U hc ha one_pos,(E.bump 1).fixed_growth M,
    hseg,hsize,hupper] with x hg hgrow hseg hsize hupper a B b hb K hk m
  refine (hg b hb K hk).band_geometry (hgrow b hb i).1
    (fun u hu => hseg b hb u (by change -(B+1) ≤ u; linarith) K hk) ?_ ?_ m
  · intro s hs
    have hu : -(B+1) ≤ s.re := by linarith [hs.1]
    have he := hsize b hb s.re hu s.im hs.2.le
    have h1 : 4 ≤ (L.path a b i (point s.re s.im)).re := he.1.1
    have h2 : -1 < (L.path a b i (point s.re s.im)).re - L.realPath a b i s.re := he.2
    rw [point_re_im] at h1 h2
    exact ⟨h1,by linarith⟩
  intro s hs hp
  have hu : -(B+1) ≤ s.re := by linarith [hs.1]
  have hp' : |(L.path a b i (point s.re s.im)).im| ≤ Real.pi/2 := by simpa using hp
  have hh := hupper b hb s.re hu s.im hs.2.le hp' K hk
  change (L.sideFn a b i A K (point s.re s.im)).re ≤ Real.exp (L.path a b i (point s.re s.im)).re at hh
  rwa [point_re_im] at hh
theorem holomorphic_band (i : Fin (n+1)) (M U : ℝ) (ha : 0 ≤ A) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∃ P : CauchyGreen.Band, P.f = L.path a b i ∧ P.L = L.sideFn a b i A K ∧
        P.O = envelope (-B) (L.rate a b i) ∧ P.D = P.O ∧ P.order = m ∧ P.b = -B ∧ P.δ = 0 ∧
        P.v = L.sideLevel a b i A K ∧ P.m = steepness (L.velocity a b i) ∧
        ∀ z ∈ P.W, -B ≤ z.re ∧ |z.im| ≤ 2/L.rate a b i z.re ∧ |(P.f z).im| ≤ Real.pi/2 := by
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  filter_upwards [E.holomorphic_geometry i M U hc ha one_pos,E.forward_band_geometry i M U ha]
    with x hg hb a B b htest K hk
  have hg := hg b htest K hk
  have hb := hb b htest K hk m
  let P := hb.holomorphic hm (fun z hz => (hg.env_strip hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hg.env_strip hz).2.1.differentiableAt.differentiableWithinAt)
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun z hz => ?_⟩
  obtain ⟨he,hp,_⟩ := hb.thick_sector (hb.widen (δ := 0) (by norm_num) hz)
  exact ⟨hz.1,he.2.le,hp⟩
lemma forward_slab (Y : ℝ) (i : Fin (n+1)) (hW : 0 < W) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) Y b →
      L.SlabData a b i (envelope (-B) (L.rate a b (prev i))) (L.path a b i) (-B) W := by
  obtain ⟨_,_,hs⟩ := (E.bump 1).forward_estimate Y 2 1 (show prev i ≤ prev i from le_rfl)
  obtain ⟨_,_,ht⟩ := (E.bump 1).forward_estimate Y W 1 (show i ≤ i from le_rfl)
  have hw : 0 < (1:ℝ)/(W+1) := by positivity
  filter_upwards [hs 1 one_pos,ht (1/(W+1)) hw,(E.bump 1).forward_rates Y] with x hs ht hd a B b hb
  rw [show (E.bump 1).a x = a from rfl] at hs ht hd
  have hp (j : Fin (n+1)) (z : ℂ) (hz : -B ≤ z.re) : 0 < L.rate a b j z.re := by
    have hh := (hd b hb _ (by linarith : -(B+1) ≤ z.re) j).1
    unfold rate
    linarith [hh.lower,hh.large]
  refine ⟨fun z hz hm => ⟨by linarith,(lt_div_iff₀ (hp _ z hz)).mpr hm⟩,?_,?_⟩
  · intro z hz hm
    have hh := (hs b hb z ⟨by change -(B+1) ≤ z.re; linarith,(le_div_iff₀ (hp _ z hz)).mpr (by linarith)⟩).phase_error
    have h := abs_sub_abs_le_abs_sub (L.path a b (prev i) z).im (z.im * L.rate a b (prev i) z.re)
    rw [abs_mul,abs_of_pos (hp _ _ hz)] at h
    linarith
  intro z hz hm
  have hh := ht b hb z ⟨by change -(B+1) ≤ z.re; linarith,(le_div_iff₀ (hp _ z hz)).mpr hm⟩
  have he : (1:ℝ)/(W+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨hh.analytic.differentiableAt,hh.real_error.trans he,hh.phase_error.trans ?_⟩
  rw [one_div_mul_eq_div,div_le_one (by positivity)]
  linarith
end Hilbert16.Flags.Layout.Horizon
end
end -- module Hilbert16.Flags.Journey.Band
section -- module Hilbert16.Flags.Journey.Strip
noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {M A U Y C ε T : ℝ} {N : ℕ}
open Defects
lemma forward_taylor {w : E.Packet M → ℝ} (hr : L.dep r) (hw : Width (E.packets M) w ((E.forward M).D (L.child r))) :
    ∀ᶠ p in slab (E.packets M) w, |(sample ((E.forward M).P r) p).re - (E.forward M).F r p.1|
      ≤ (E.forward M).F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  let R := E.forward M
  have h := E.forward_smooth M
  refine h.child_taylor hr hw (E.forward_controlled hw) (fun i hi => ?_) ?_
  · exact (R.vertical w).holo_at (B:=fun p => E.B p.1) (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
      (hw.zero (h.D_grows _)) hi 2
  refine Eventually.of_forall fun a => ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1:ℝ)<0) one_pos] with v hv
  have hu : point (R.height a) v ∈ window (E.B a.1) := by
    have ht : -E.B a.1 ≤ R.height a := a.2.2.2
    simp only [window,mem_ofPred_eq,point_re,point_im,abs_lt]
    exact ⟨by linarith,hv⟩
  have he := L.path_conj (R.anchor a) (a.2.1.2.symmetric _ hu) r
  change (L.path (R.anchor a) (R.test a) r (point (R.height a) (-v))).re = _
  rw [point_neg]
  exact (congrArg Complex.re he).trans (conj_re _)
variable (H : L.Fixed M)
include H
lemma forward_strip (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) (j : Fin (n+1)) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B Y b → ∀ u, -B ≤ u → ∀ t, |t| ≤ C / L.rate a b j u →
    |L.phase a b j u t| ≤ Real.pi/2 → L.Strip M U ε N j t (fun k => L.realPath a b k u)
      (fun k => L.rate a b k u) (fun k => L.path a b k (point u t))
      (fun k p => L.sideRe a b k A p u t) := by
  let R := E.forward Y
  let w := fun a => C / R.D j a
  have h := E.forward_smooth Y
  have hw : Width (E.packets Y) w (R.D j) := h.width C j
  have hb := E.forward_controlled hw
  have h₁ : ∀ᶠ p in R.sector w j, ∀ k < j,
      PhaseComparison (R.angle j p) (R.angle k p) (R.D j p.1) (R.D k p.1) ∧
        max 1 ε ≤ R.D k p.1 * Real.cos (R.angle k p) := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k < j
    · exact ((h.relative_phase hk hw hb).and
        ((h.nesting hk hw hb).eventually_ge_atTop _)).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => (hk hh).elim
  have h₂ : ∀ᶠ p in R.sector w j, ∀ r, L.dep r → L.child r = j →
      (∀ K ∈ Icc 2 U, 0 ≤ (sample (R.side j A K) p).re →
        16 * Real.cos (R.angle j p) * R.Z j p.1 ≤ M * (sample (R.P r) p).re) ∧
      R.F r p.1 - (sample (R.P r) p).re ≤ R.F r p.1 ^ (9/8:ℝ) * p.2^2 := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r ∧ L.child r = j
    · obtain ⟨hr,rfl⟩ := hr
      filter_upwards [h.dep_dominant H hA hr Y U hw hb,(E.forward_taylor hr hw).filter_mono inf_le_left,
        (E.forward_window hw).filter_mono inf_le_left] with p hp ht hz _ _
      have hg := p.1.2.1.2.bounded _ hz r hr
      exact ⟨fun K hK hs => hp K hK hs (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hg)),
        by rw [abs_sub_comm] at ht; exact le_of_abs_le ht⟩
    exact Eventually.of_forall fun _ h h' => (hr ⟨h,h'⟩).elim
  have h₃ : ∀ᶠ p in R.sector w j, L.Strip M U ε N j p.2
      (fun k => R.F k p.1) (fun k => R.D k p.1) (fun k => sample (R.P k) p)
      (fun k K => (sample (R.side k A K) p).re) := by
    have hv := (h.angular j hw hb).value
    have hv' := (hv.real_error hw).eventually (Icc_mem_nhds (by norm_num : -(1:ℝ)<0) one_pos)
    filter_upwards [R.in_sector,h₁,h₂,h.realZ_bounds hw hb,h.side_poly (H.pos.le.trans hA) hN hw hb,
      eventually_inf_principal.mp (h.side_inside he hw hb A),
      hv.phase_size.filter_mono inf_le_left,hv'.filter_mono inf_le_left] with p ht hp hd ha hs hl hi hr
    rw [signed_eq_abs hi.1] at hi
    exact ⟨ht,hi.2.2,abs_le.mpr hr,fun k hk => (hp k hk).1,fun k hk => (hp k hk).2,ha,fun K hK => (hs K hK).1,
      fun K hK he => (hl he K hK.1).2,fun K hK => (hs K hK).2,
      fun r hr hh => (hd r hr hh).1,fun r hr hh => (hd r hr hh).2⟩
  exact E.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp h₃))
theorem along (hi : i ≠ 0) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B Y b → L.Along a b M A B C U ε N i T := by
  let R := E.forward Y
  have hd : ∀ᶠ p in E.packets Y, ∀ r, L.dep r →
      R.F r p ≤ M * R.Z (L.child r) p ∧ R.Z (L.child r) p ≤ M * R.F r p := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · exact (H.real_bounds hr).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hr h).elim
  have hg := ((R.grows (prev i)).1.eventually_ge_atTop T).and
    (((R.grows i).2.1 _ (prev_lt hi)).eventually_ge_atTop T)
  have hs := eventually_all.mpr (E.forward_strip H (Y := Y) (C := C) hA hN he)
  filter_upwards [E.forward_rates Y, E.forward_adjacent_eight Y hi, E.packets_iff.mp hd,
    E.packets_iff.mp hg, E.far.anchors.mono fun _ h => h.2,hs]
    with x ha hb hd hg hf hs a B b hh
  have h (j) (u) (hu : -B ≤ u) := (ha b hh u hu j).1
  have h' (j k) (hjk : k < j) (u) (hu : -B ≤ u) := (ha b hh u hu j).2 _ hjk
  have E : Track (Ici (-B)) M (L.realPath a b) i := by
    refine ⟨convex_Ici _,hi,by linarith [H.large],h,h',fun u hu => ?_⟩
    refine (hb b hh _ hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H.large ?_) ?_)
    · have hp := (h' _ _ (prev_lt hi) u hu).large
      exact le_trans (by norm_num) hp
    · linarith [(h (prev i) u hu).large,(h (prev i) u hu).lower]
  refine ⟨E,?_,hg b hh,fun r hr u hu => hd b hh u hu r hr,?_⟩
  · intro u hu
    refine le_trans ?_ (E.le (Fin.zero_le _) hu)
    rw [L.realPath_rule _ (hh.real (real_mem_window hu))]
    simp only [realRule,L.zero_free,↓reduceIte, slow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hf
  intro j z hz
  have hp := (E.log j).speed_pos hz.1
  have hsector : |L.phase a b j z.re z.im| ≤ Real.pi/2 := by simpa only [phase,point_re_im] using hz.2.2
  have h₁ := hs j b hh _ hz.1 _ ((le_div_iff₀ hp).mpr hz.2.1) hsector
  simpa only [sideRe,point_re_im] using h₁
end Hilbert16.Flags.Layout.Horizon
end
end -- module Hilbert16.Flags.Journey.Strip
section -- module Hilbert16.Flags.Journey.Test
noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {M A : ℝ} {N : ℕ}
lemma forward_deriv (Y : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B Y b → ∀ z ∈ L.angularStrip a b i B 2,
      ‖deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re := by
  obtain ⟨_,_,he⟩ := E.forward_estimate Y 2 1 (show i ≤ i from le_rfl)
  filter_upwards [he 1 one_pos] with x h a B b hb z hz
  have ht := h b hb z hz
  have hd : 0 ≤ L.rate a b i z.re := by linarith [ht.speed,ht.large]
  have hh := norm_sub_norm_le (deriv (L.path a b i) z) (L.rate a b i z.re : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hd] at hh
  linarith [ht.derivative]
theorem testPath_common (H : L.Fixed M) (ha : M ≤ A) (U Y : ℝ) (hN : U+1 < (N:ℝ)) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U, ∃ D : L.TestPath a b A B U p,
      D.M = M ∧ D.N = N := by
  classical
  have hA := H.pos.le.trans ha
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have ht : ∀ᶠ x in s₀, ∀ i : Fin (n+1), i ≠ 0 → ∀ b, L.Holo (E.B x) Y b → L.Along (E.a x) b M A (E.B x) 2 U 1 N i 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (E.along H hi ha hN one_pos).mono fun _ hh _ => hh
  filter_upwards [ht,E.forward_rates Y,eventually_all.mpr (E.forward_deriv Y),
    eventually_all.mpr (fun i => E.holomorphic_geometry i Y U hc hA one_pos),
    eventually_all.mpr (fun i => E.holomorphic_band i Y U hA 1 le_rfl),
    eventually_all.mpr (fun i => E.forward_slab Y i (extent_pos M)),
    eventually_all.mpr (E.forward_strip H (Y := Y) (C := 2) ha hN one_pos)]
    with x ht hr hd hg hP hw hs a B b hb p hp
  have hb' := hb.on_smaller (show B ≤ B+1 by linarith)
  choose P hf hL ho hD horder hleft hzero hv hm hsector using fun i => hP i b hb p hp
  refine ⟨⟨M,N,H,ha,hp,hN,fun i u hu => (hr b hb' u hu i).1,
    fun i j hj u hu => (hr b hb' u hu i).2 _ hj,fun i hi => ht i hi b hb',
    fun i u hu => L.path_real _ (hb'.real (real_mem_window hu)) i,
    P,hf,hL,ho,hleft,hv,?_,fun i => ⟨hg i b hb p hp,hD i,hzero i,(ho _).symm ▸ hw i b hb,hd i b hb'⟩⟩,rfl,rfl⟩
  intro i z hz
  have hp := (hg i b hb p hp).at_height hz.1
  have he := hs i b hb' _ hz.1 _ ((le_div_iff₀ hp.turn.rate).mpr hz.2.1) (by
    simpa only [phase,point_re_im] using hz.2.2)
  simpa only [sideRe,point_re_im] using he
end Hilbert16.Flags.Layout.Horizon
end
end -- module Hilbert16.Flags.Journey.Test
section -- module Hilbert16.Flags.JointPath
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : α} {b b' : Fin (n+1) → ℂ → ℂ} {z : ℂ}
lemma path_eq_at (h : ∀ i,L.dep i → b i z = b' i z) (i : Fin (n+1)) :
    L.path a b i z = L.path a b' i z := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b,L.path_rule a b']
    exact L.rule_congr (h i) (fun j hj _ => ih j hj)
public def jointPath (a : α) (g : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (w : ℂ × Y) :=
  L.path a (fun j _ => g j w.2) i w.1
lemma jointPath_at {g : Fin (n+1) → Y → ℂ} {y : Y} (h : ∀ i,L.dep i → g i y = b i z) (i : Fin (n+1)) :
    L.jointPath a g i (z,y) = L.path a b i z := L.path_eq_at (b := fun j _ => g j y) h _
lemma jointPath_dep {g : Fin (n+1) → Y → ℂ} {i : Fin (n+1)} (hi : L.dep i) :
    L.jointPath a g i = fun w => (∑ j,(L.coeff i j : ℂ) * Complex.exp (L.jointPath a g j w)) + g i w.2 := by
  funext w
  unfold jointPath
  rw [L.path_rule,rule,if_pos hi]
lemma jointPath_free {g : Fin (n+1) → Y → ℂ} {i : Fin (n+1)} (hi : ¬ L.dep i) (b) :
    L.jointPath a g i = L.path a b i ∘ Prod.fst :=
  funext fun _ => L.free_path_independent _ _ _ _ hi
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {g : Fin (n+1) → Y → ℂ} {y : Y}
theorem jointPath_analytic {i : Fin (n+1)} (hg : ∀ j ≤ i,L.dep j → AnalyticAt ℂ (g j) y)
    (hf : ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a b j) z) :
    AnalyticAt ℂ (L.jointPath a g i) (z,y) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hd : L.dep i
    · rw [L.jointPath_dep hd]
      refine (Finset.analyticAt_fun_sum _ (fun j _ => ?_)).add ((hg _ le_rfl hd).comp_of_eq analyticAt_snd rfl)
      by_cases hj : L.coeff i j = 0
      · simp only [hj,ofReal_zero,zero_mul]; exact analyticAt_const
      have hk := (L.coeff_le_child hj).trans_lt (L.child_lt hd)
      exact analyticAt_const.mul (ih j hk (fun k h => hg k (h.trans hk.le)) (fun k h => hf k (h.trans hk.le))).cexp
    rw [L.jointPath_free hd b]
    exact (hf _ le_rfl hd).comp_of_eq analyticAt_fst rfl
public def jetPoint (b : Fin (n+1) → ℂ → ℂ) (t : ℝ) : ℂ × (Fin (n+1) → ℂ) :=
  ((t:ℂ),fun i => if L.dep i then b i t else 0)
lemma realPath_joint (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) :
    L.realPath a b i = (Complex.re ∘ L.jointPath a (fun j (v : Fin (n+1) → ℂ) => v j) i) ∘ L.jetPoint b := by
  funext t
  exact congrArg Complex.re (L.jointPath_at (fun j hj => if_pos hj) i).symm
public structure Matches (b b' : Fin (n+1) → ℂ → ℂ) (z : ℂ) : Prop where
  target : ∀ i,L.dep i → b i z = b' i z
  center : ∀ i,L.dep i → b i z.re = b' i z.re
  speed : ∀ i,L.dep i → ∃ v,HasDerivAt (fun t : ℝ => b i t) v z.re ∧ HasDerivAt (fun t : ℝ => b' i t) v z.re
variable {L} (h : L.Matches b b' z)
include h
lemma Matches.path (i : Fin (n+1)) : L.path a b i z = L.path a b' i z := L.path_eq_at h.target i
lemma Matches.ray (i : Fin (n+1)) : L.realPath a b i z.re = L.realPath a b' i z.re :=
  congrArg Complex.re (L.path_eq_at h.center i)
lemma Matches.jet : ∃ v,HasDerivAt (L.jetPoint b) v z.re ∧ HasDerivAt (L.jetPoint b') v z.re := by
  have ht (i) : ∃ v,HasDerivAt (fun t => (L.jetPoint b t).2 i) v z.re ∧
      HasDerivAt (fun t => (L.jetPoint b' t).2 i) v z.re := by
    by_cases hi : L.dep i
    · simpa [jetPoint,hi] using h.speed i hi
    simp only [jetPoint,hi,ite_false]
    exact ⟨0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  choose v hv hu using ht
  exact ⟨_,Complex.ofRealCLM.hasDerivAt.prodMk (hasDerivAt_pi.mpr hv),
    Complex.ofRealCLM.hasDerivAt.prodMk (hasDerivAt_pi.mpr hu)⟩
theorem Matches.rate (i : Fin (n+1)) (hf : ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a b j) (z.re:ℂ)) :
    L.rate a b i z.re = L.rate a b' i z.re := by
  let g := fun j (v : Fin (n+1) → ℂ) => v j
  let F := Complex.re ∘ L.jointPath a g i
  have ha : AnalyticAt ℝ F (L.jetPoint b z.re) :=
    (Complex.reCLM.analyticAt _).comp ((L.jointPath_analytic
      (fun j _ _ => (ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _) hf).restrictScalars)
  have he : L.jetPoint b z.re = L.jetPoint b' z.re := by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : L.dep i <;> simp [jetPoint,hi,h.center]
  obtain ⟨v,hv,hu⟩ := h.jet
  have ht := ha.differentiableAt.hasFDerivAt
  have hk := (ht.comp_hasDerivAt _ hv).deriv
  have hd := ((he ▸ ht).comp_hasDerivAt _ hu).deriv
  rw [he] at hk
  unfold Layout.rate
  rw [L.realPath_joint,L.realPath_joint]
  exact hk.trans hd.symm
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.JointPath
section -- module Hilbert16.Flags.TargetShape
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ)
public def targetZone (A B p : ℝ) (i : Fin (n+1)) : Set ℂ :=
  {z | L.FirstSector a b B 2 i z ∧ 0 ≤ (L.sideFn a b i A p z).re}
public def targetCore (B : ℝ) (i : Fin (n+1)) (ε : ℝ) : Set ℂ :=
  {z | L.FirstSector a b B 2 i z ∧ ε ≤ L.rate a b i z.re * L.cosine a b i z}
public def targetActive (A B p : ℝ) (i : Fin (n+1)) (ε : ℝ) : Set ℂ :=
  {z ∈ L.targetZone a b A B p i | ∀ j,i < j → z ∉ L.targetCore a b B j ε}
variable {L a b} {b' : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p : ℝ}
namespace Matches
variable (h : L.Matches b b' z)
include h
theorem symm : L.Matches b' b z :=
  ⟨fun i hi => (h.target i hi).symm,fun i hi => (h.center i hi).symm,
    fun i hi => by obtain ⟨v,hv,hw⟩ := h.speed i hi; exact ⟨v,hw,hv⟩⟩
theorem side (i : Fin (n+1)) : L.sideFn a b i A p z = L.sideFn a b' i A p z := by
  simp only [sideFn,h.path]
variable (D : L.TestPath a b A B U p) (hu : -B ≤ z.re)
include D hu
theorem rates (i : Fin (n+1)) : L.rate a b i z.re = L.rate a b' i z.re := by
  refine h.rate i (fun j hj _ => ?_)
  have ht := (D.geo i).strip z.re (by linarith) 0 (by
    rw [abs_zero]; exact div_nonneg (by norm_num) (D.rate_pos i hu).le)
  simpa only [point_zero] using ht.2 j hj
theorem sector (i : Fin (n+1)) : z ∈ D.sector i ↔ L.FirstSector a b' B 2 i z := by
  simp only [TestPath.sector,mem_ofPred_eq,FirstSector,h.rates D hu,h.path]
theorem zone (i : Fin (n+1)) : z ∈ D.zone i ↔ z ∈ L.targetZone a b' A B p i := by
  unfold targetZone
  rw [mem_ofPred_eq,← h.side,← h.sector D hu]
  exact ⟨fun hz => ⟨D.zone_sector _ hz,D.zone_buffer hz⟩,fun hz => (D.zone_iff hz.1).mpr hz.2⟩
theorem core (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    z ∈ D.core i ε ↔ z ∈ L.targetCore a b' B i ε := by
  rw [D.core_iff he,h.sector D hu]
  simp only [targetCore,mem_ofPred_eq,TestPath.margin,cosine,h.rates D hu,h.path]
theorem collar (i : Fin (n+1)) (ε : ℝ) :
    z ∈ L.goodCollar a b i ε ↔ z ∈ L.goodCollar a b' i ε := by
  simp only [goodCollar,mem_ofPred_eq,cosine,h.rates D hu,h.path]
theorem annulus (i : Fin (n+1)) :
    z ∈ D.annulus i ↔ z ∈ L.targetZone a b' A B p i ∧
      ∀ j,i < j → 1/4 ≤ |z.im| * L.rate a b' j z.re := by
  simp only [TestPath.annulus,mem_ofPred_eq,TestPath.breadth,h.zone D hu,h.rates D hu]
omit h D hu in
theorem active {β : Type} {m : Filter β} (T : L.Moving m A B U p) (x : β)
    (h : L.Matches (T.b x) b' z) (hu : -B ≤ z.re) (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    z ∈ T.active i ε x ↔ z ∈ L.targetActive (T.a x) b' A B p i ε := by
  simp only [Moving.active,Moving.zone,Moving.core,mem_ofPred_eq,h.zone (T.D x) hu,
    h.core (T.D x) hu _ he,targetActive]
end Matches
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TargetShape
section -- module Hilbert16.Flags.IndependentTargets
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ}
lemma Moving.narrow_strip {drift : Option ℝ} (T : L.Moving m A B U p drift) {δ : ℝ} (hd : 0 < δ) (i : Fin (n+1)) (k : ℕ) :
    ∀ᶠ x in T.points k (T.zone i),|x.2.im| ≤ δ := by
  filter_upwards [T.here k (T.zone i),(T.val_large i k _).eventually_ge_atTop (4/δ)] with x hx ht
  have hu := (T.back k x.1).le.trans hx.2
  have hz := ((T.D x.1).zone_sector i hx.1).2.1
  have hl : T.val i x / 2 ≤ L.rate (T.a x.1) (T.b x.1) i x.2.re := ((T.D x.1).rates _ _ hu).lower
  have hv := (div_le_iff₀ hd).mp ht
  have he := mul_le_mul_of_nonneg_right hl hd.le
  have hp := (T.D x.1).rate_pos i hu
  apply le_of_mul_le_mul_right _ hp
  linarith
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
public structure TargetFamily (L : Layout f l n) (m : Filter β) (B : ℝ) where
  anchor : β → α
  place : β → ℂ
  far : L.Approach m anchor (fun x => (place x).re)
  lower : ∀ᶠ x in m,-B ≤ (place x).re
  background : β → Fin (n+1) → ℂ → ℂ
  ord : β → Y
namespace TargetFamily
variable (P : L.TargetFamily m B (Y := Y))
public def point (x : β) : Transfer.Point n Y :=
  (fun i => Complex.exp (L.path (P.anchor x) (P.background x) i (P.place x)),P.ord x)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
public def front : L.Horizon m where
  a := P.anchor
  B := fun x => min B (1-(P.place x).re)
  limit := B
  upper := .of_forall fun _ => min_le_left ..
  far := P.far.forward (C:=1) (.of_forall fun x => by
    change (P.place x).re-1 ≤ -min B (1-(P.place x).re)
    linarith [min_le_right B (1-(P.place x).re)])
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma step {x : β} {u : ℝ} (hl : -B ≤ u) (hu : (P.place x).re-1 ≤ u) :
    -P.front.B x ≤ u := by
  change -min B (1-(P.place x).re) ≤ u
  have h : -u ≤ min B (1-(P.place x).re) := le_min (by linarith) (by linarith)
  linarith
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_lower : ∀ᶠ x in m,-P.front.B x ≤ (P.place x).re :=
  P.lower.mono fun _ hx => P.step hx (sub_le_self _ zero_le_one)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_test {M : ℝ} {b : Fin (n+1) → ℂ → ℂ} {x : β} (hb : L.Holo B M b) :
    L.Holo (P.front.B x) M b := hb.on_smaller (min_le_left ..)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_strip [l.NeBot] (M C : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in m, ∀ b, L.Holo B M b → -B ≤ (P.place x).re → ∀ v, |v| ≤ C / L.rate (P.anchor x) b i (P.place x).re →
      Flags.point (P.place x).re v ∈ window B ∧ 0 < (L.path (P.anchor x) b i (Flags.point (P.place x).re v)).re ∧
        ∀ j ≤ i, AnalyticAt ℂ (L.path (P.anchor x) b j) (Flags.point (P.place x).re v) := by
  filter_upwards [P.front.holomorphic_strip M C i,P.front.upper] with x hx hh b hb hu v hv
  obtain ⟨hw,hs⟩ := hx b (P.front_test hb) _ (P.step hu (sub_le_self _ zero_le_one)) v hv
  change P.front.B x ≤ B at hh
  exact ⟨⟨by linarith [hw.1],hw.2⟩,hs⟩
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_packets {M : ℝ} {H : P.front.Packet M → Prop} (he : ∀ᶠ p in P.front.packets M,H p) :
    ∀ᶠ x in m,∀ b (hb : L.Holo B M b) (hu : -B ≤ (P.place x).re),
      H ⟨x,⟨b,P.front_test hb⟩,⟨(P.place x).re,P.step hu (sub_le_self _ zero_le_one)⟩⟩ :=
  (P.front.packets_iff.mp he).mono fun _ h _ hb hu => h _ (P.front_test hb) _ (P.step hu (sub_le_self _ zero_le_one))
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_estimate [l.NeBot] (M C : ℝ) (k : ℕ) {i r : Fin (n+1)} (hi : i ≤ r) :
    ∃ K : ℝ,0 < K ∧ ∀ ε > 0,∀ᶠ x in m,∀ b,L.Holo B M b → P.place x ∈ L.angularStrip (P.anchor x) b r B C →
      Estimate (L.path (P.anchor x) b i) (P.place x) (L.realPath (P.anchor x) b i (P.place x).re)
        (L.rate (P.anchor x) b i (P.place x).re) k K ε := by
  obtain ⟨K,hK,he⟩ := P.front.forward_estimate M C k hi
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [he ε hε,P.front_lower] with x hx hu b hb hz
  exact hx b (P.front_test hb) _ ⟨hu,hz.2⟩
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_scale_estimate [l.NeBot] (M C : ℝ) (k : ℕ) {i r : Fin (n+1)} (hi : i ≤ r) :
    ∀ᶠ x in m,∀ b,L.Holo B M b → P.place x ∈ L.angularStrip (P.anchor x) b r B C →
      ‖iteratedDeriv k (Complex.exp ∘ L.path (P.anchor x) b i) (P.place x)‖ ≤
        Real.exp (2*L.realPath (P.anchor x) b i (P.place x).re) := by
  filter_upwards [P.front.forward_scale_estimate M C k hi,P.front_lower] with x hx hu b hb hz
  exact hx b (P.front_test hb) _ ⟨hu,hz.2⟩
public structure Attains (bg : Fin (n+1) → Y → ℂ) (K : Set Y) where
  test : β → Fin (n+1) → ℂ → ℂ
  line : β × ℂ → Y
  real : ∀ x i,L.dep i → ∀ t : ℝ,(test x i t).im = 0
  control : ∀ d : ℝ,∃ M,∀ᶠ x in m,L.Holo d M (test x)
  margin : ∃ δ > 0,∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ δ →
    line (x,z) ∈ K ∧ AnalyticAt ℂ (fun w => line (x,w)) z ∧ ∀ i,L.dep i → bg i (line (x,z)) = test x i z
  matchAt : ∀ᶠ x in m,L.Matches (test x) (P.background x) (P.place x) ∧ line (x,P.place x) = P.ord x
public def pad (B : ℝ) (k : ℕ) := B+10*k+1
public structure Tested (bg : Fin (n+1) → Y → ℂ) (J K : Set Y) (k : ℕ) (A U p : ℝ) where
  backstep : ℝ
  family : L.Moving m A backstep U p
  line : β × ℂ → Y
  inputs : family.Inputs bg J K line
  stage : ∀ᶠ x in m,family.stage k x ≤ (P.place x).re
  same : ∀ᶠ x in m,family.a x = P.anchor x ∧ L.Matches (family.b x) (P.background x) (P.place x) ∧
    line (x,P.place x) = P.ord x
variable {P} (h : P.Attains bg K) [l.NeBot] [m.NeBot]
include h in
private lemma Attains.prepare {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∃ (C N : ℝ) (T : L.Moving m A C U p), (∀ᶠ x in m,L.Holo (C+1) N (h.test x)) ∧
      (∀ᶠ x in m,T.a x = P.anchor x ∧ T.b x = h.test x) ∧ (∀ᶠ x in m,T.stage k x ≤ (P.place x).re) := by
  rcases P.far with ha|⟨b,hb,he,hu⟩
  · let C := pad B k
    obtain ⟨N,hN⟩ := h.control (C+1)
    have hb (i) (hi : L.dep i) : (fun x => (h.test x i (↑(1-C):ℂ)).re) =O[m] (fun _ => (1:ℝ)) := by
      refine IsBigO.of_bound N ?_
      filter_upwards [hN] with x hx
      rw [Real.norm_eq_abs,norm_one,mul_one]
      exact (abs_re_le_norm _).trans (hx.bounded _ (real_mem_window (by linarith)) i hi)
    let R : L.Ray m := ⟨P.anchor,fun _ => 1-C,.inl ha,C,.of_forall fun _ => by linarith,h.test,
      fun x i hi => h.real x i hi (1-C),hb⟩
    obtain ⟨T,_,hd,hT⟩ := hM.moving hA hp R (fun _ => show -C < 1-C by linarith) ha hN
    refine ⟨C,N,T,hN,hT,?_⟩
    filter_upwards [P.lower] with x hx
    change T.d x + 10*k ≤ _
    rw [hd]
    change 1-(B+10*k+1)+10*k ≤ _
    linarith
  obtain ⟨N,hN⟩ := h.control 1
  obtain ⟨q,hq⟩ := exists_nat_gt (U+1)
  obtain ⟨C,hC,hD⟩ := ((eventually_le_atBot (0:ℝ)).and
    ((Horizon.fixed hb).testPath_common hM hA U N hq)).exists
  have hv : ∀ᶠ x in m,L.Holo (C+1) N (h.test x) :=
    hN.mono fun x hx => hx.on_smaller (by linarith)
  let d := fun x => max (1-C) ((P.place x).re-10*k)
  have hd (x) : -C < d x := (by linarith : -C < 1-C) |>.trans_le (le_max_left ..)
  let R : L.Ray m := {
    anchor := P.anchor
    height := d
    far := P.far.forward (C:=10*k) (.of_forall fun _ => le_max_right ..)
    backstep := C
    lower := .of_forall fun x => (hd x).le
    test := h.test
    real := fun x i hi => h.real x i hi (d x)
    bounded := fun i hi => IsBigO.of_bound N (hv.mono fun x hx => by
      rw [Real.norm_eq_abs,norm_one,mul_one]
      exact (abs_re_le_norm _).trans (hx.bounded _ (real_mem_window (by linarith [hd x])) i hi)) }
  have hg : ∀ᶠ x in m,∃ D : L.TestPath (R.anchor x) (R.test x) A C U p,D.M=M ∧ D.N=q := by
    filter_upwards [he,hv] with x he hx
    rw [show R.anchor x = b from he]
    exact hD _ hx p hp
  obtain ⟨T,_,hd',hT⟩ := R.prepared hd hg
  refine ⟨C,N,T,hv,hT,?_⟩
  filter_upwards [hu.eventually_ge_atTop (1-C+10*k)] with x hx
  change T.d x + 10*k ≤ _
  rw [hd']
  change max (1-C) ((P.place x).re-10*k)+10*k ≤ _
  rw [max_eq_right (by linarith)]
  linarith
include h in
theorem Attains.tested_fixed {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (hk : IsCompact K) (hj : K ⊆ J) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∃ T : P.Tested bg J K k A U p,T.line = h.line := by
  obtain ⟨C,N,T,hN,hT,hs⟩ := h.prepare hM hA k hp
  obtain ⟨δ,hδ,hm⟩ := h.margin
  have hw : ∀ᶠ x in T.points 0 (T.zone 0),h.line x ∈ K ∧ AnalyticAt ℂ (fun w => h.line (x.1,w)) x.2 ∧
      ∀ i,L.dep i → bg i (h.line x) = T.b x.1 i x.2 := by
    filter_upwards [(T.anchor _ _).eventually hm,T.narrow_strip hδ _ _,(T.anchor _ _).eventually hT] with x hx hu ht
    rw [ht.2]
    exact hx _ hu
  have hv : ∀ᶠ x in m,L.Holo C N (T.b x) := by
    filter_upwards [hT,hN] with x ht hn
    rw [ht.2]
    exact hn.on_smaller (by linarith)
  have hi : T.Inputs bg J K h.line :=
    ⟨hj,⟨hk,hw.mono fun _ hx => hx.1,hw.mono fun _ hx => hx.2.1⟩,hw.mono fun _ hx => hx.2.2,N,hv⟩
  refine ⟨⟨C,T,h.line,hi,hs,?_⟩,rfl⟩
  filter_upwards [hT,h.matchAt] with x hx hm
  exact ⟨hx.1,hx.2.symm ▸ hm.1,hm.2⟩
include h in
theorem Attains.tested_line (hk : IsCompact K) (hj : K ⊆ J) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∀ᶠ A in atTop,∃ T : P.Tested bg J K k A U p,T.line = h.line := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [eventually_ge_atTop M] with A hA
  exact h.tested_fixed hM hA hk hj k hp
include h in
theorem Attains.tested (hk : IsCompact K) (hj : K ⊆ J) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∀ᶠ A in atTop,Nonempty (P.Tested bg J K k A U p) :=
  (h.tested_line hk hj k hp).mono fun _ ⟨T,_⟩ => ⟨T⟩
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.IndependentTargets
section -- module Hilbert16.Flags.InteriorFilter
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def interiorFilter : Filter (Point n Y) where
  sets := {s | ∃ J ∈ 𝓝 y, ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points d (T.core (Fin.last n) 1), T.point ord x ∈ s}
  univ_sets := ⟨univ,univ_mem,0,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => univ_mem⟩
  sets_of_superset := by
    rintro _ _ ⟨J,hJ,d,h⟩ ht
    refine ⟨J,hJ,d,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord K hi
    exact (h T hi).mono fun _ hx => ht hx
  inter_sets := by
    rintro _ _ ⟨J,hJ,d,h⟩ ⟨K,hK,e,g⟩
    refine ⟨J ∩ K,inter_mem hJ hK,max d e,?_⟩
    filter_upwards [h,g] with A h g β m _ B U p T ord W hi
    exact ((h T (hi.mono inter_subset_left)).filter_mono (T.later (le_max_left _ _))).and
      ((g T (hi.mono inter_subset_right)).filter_mono (T.later (le_max_right _ _)))
lemma interiorFilter_le : L.interiorFilter bg y ≤ L.ambient bg y := by
  rintro s ⟨J,hJ,h⟩
  refine ⟨J,hJ,0,?_⟩
  filter_upwards [h] with A h β m _ B U p T ord K hi
  exact (h T hi).filter_mono (T.core_zone _ _ ⟨one_pos,le_rfl⟩)
lemma interiorFilter_snd : Tendsto Prod.snd (L.interiorFilter bg y) (𝓝 y) :=
  (L.ambient_snd bg y).mono_left (L.interiorFilter_le bg y)
variable [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {g : X → Y}
lemma interiorFilter_map [CompleteSpace Y] (hg : AnalyticAt ℂ g x) :
    Tendsto (Prod.map id g) (L.interiorFilter (fun i => bg i ∘ g) x) (L.interiorFilter bg (g x)) := by
  rintro s ⟨J,hJ,d,h⟩
  let K := {x | AnalyticAt ℂ g x ∧ g x ∈ J}
  refine ⟨K,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually hJ),d,?_⟩
  filter_upwards [h] with A h β m _ B U p T ord W hi
  exact h T (hi.compose (fun _ hx => hx.1) (fun _ hx => hx.2))
lemma interiorFilter_append [LocallyCompactSpace X] (x : X) :
    Tendsto append ((L.interiorFilter bg y) ×ˢ 𝓝 x) (L.interiorFilter (fun i => bg i ∘ Prod.fst) (y,x)) := by
  rintro s ⟨U,hU,d,h⟩
  rw [nhds_prod_eq] at hU
  obtain ⟨J,hJ,K,hK,hU⟩ := mem_prod_iff.mp hU
  obtain ⟨S,hs,hS,hk⟩ := exists_compact_subset (isOpen_interior) (mem_interior_iff_mem_nhds.mpr hK)
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr ⟨x,interior_subset hS⟩
  have hu : J ×ˢ S ⊆ U := fun w hw => hU ⟨hw.1,interior_subset (hk hw.2)⟩
  have he : ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, append (w,t) ∈ s := by
    refine ⟨J,hJ,d,?_⟩
    filter_upwards [h] with A h β m _ B U p T ord W hi
    exact (T.every_wide S (O := T.core (Fin.last n) 1)).mp (h _ ((hi.wide S hs).mono hu))
  exact mem_prod_iff.mpr ⟨_,he,_,mem_interior_iff_mem_nhds.mp hS,fun w hw => hw.1 _ hw.2⟩
variable {L bg y} {D : Tree n Y (n+1)} {J : Set Y} {e : Exponent (n+1)}
omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
lemma Certified.interior_residual (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (residualValue D e) (L.interiorFilter bg y) (𝓝 0) := by
  obtain ⟨d,hd⟩ := h.recovery hv
  intro s hs
  refine ⟨J,hj,d,?_⟩
  filter_upwards [hd] with A ha β m _ B U p T ord K hi
  exact (ha T hi).eventually hs
omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
theorem Certified.interior_limit (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (D.root / powerFn e) (L.interiorFilter bg y) (𝓝 (D.array e.toList y)) := by
  have ht := (h.legal.analytic_array e.toList _ (mem_of_mem_nhds hj)).continuousAt.tendsto.comp (L.interiorFilter_snd bg y)
  have hu := (h.interior_residual hv hj).add ht
  rw [zero_add] at hu
  exact hu.congr' (.of_forall fun _ => sub_add_cancel _ _)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.InteriorFilter
section -- module Hilbert16.Flags.TargetRecovery
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n k : ℕ}
  {L : Layout f l n} {A B U p : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {P : L.TargetFamily m B (Y := Y)}
public def select (P : L.TargetFamily m B (Y := Y)) (x : β) := (x,P.place x)
lemma pad_ge (B : ℝ) (k : ℕ) : B ≤ pad B k := by unfold pad; linarith [Nat.cast_nonneg (α := ℝ) k]
namespace Tested
variable (T : P.Tested bg J K k A U p)
include T
lemma same_point : T.family.point T.line ∘ P.select =ᶠ[m] P.point := by
  filter_upwards [T.same] with x hx
  refine Prod.ext (funext fun i => ?_) hx.2.2
  change Complex.exp (L.path (T.family.a x) (T.family.b x) i (P.place x)) = _
  rw [hx.1,hx.2.1.path];rfl
lemma capture {S : β → Set ℂ} (h : ∀ᶠ x in m,P.place x ∈ S x) :
    Tendsto P.select m (T.family.points k S) := by
  intro s hs
  change ∀ᶠ x in m,P.select x ∈ s
  filter_upwards [T.stage,h,T.family.every.mp hs] with x ht hx hh
  exact hh _ hx ht
lemma zone (i : Fin (n+1)) (hs : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    Tendsto P.select m (T.family.points k (T.family.zone i)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.zone (T.family.D x) hu i).mpr
  rw [hx.1]
  exact ⟨⟨hu,hs.1.2⟩,hs.2⟩
lemma core (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hs : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    Tendsto P.select m (T.family.points k (T.family.core i ε)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.core (T.family.D x) hu i he).mpr
  rw [hx.1]
  exact ⟨⟨hu,hs.1.2⟩,hs.2⟩
lemma collar (i : Fin (n+1)) (ε : ℝ)
    (hs : ∀ᶠ x in m,P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε) :
    Tendsto P.select m (T.family.points k (T.family.collar i ε)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.collar (T.family.D x) hu i ε).mpr
  rwa [hx.1]
lemma active (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hs : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i ε) :
    Tendsto P.select m (T.family.points k (T.family.active i ε)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (Matches.active T.family x hx.2.1 hu i he).mpr
  rw [hx.1]
  refine ⟨⟨⟨hu,hs.1.1.2⟩,hs.1.2⟩,fun j hj h => ?_⟩
  exact hs.2 j hj ⟨⟨hs.1.1.1,h.1.2⟩,h.2⟩
lemma concentration {q : ℕ} {D : Tree n Y q} {S : β → Set ℂ}
    (ht : Tendsto (T.family.eval T.line D.root - D.centerValue ∘ T.line) (T.family.points k S) (𝓝 0))
    (hs : Tendsto P.select m (T.family.points k S)) :
    Tendsto (D.root ∘ P.point - D.centerValue ∘ P.ord) m (𝓝 0) :=
  (ht.comp hs).congr' (T.same_point.fun_comp (D.root - D.centerValue ∘ Prod.snd))
end Tested
variable [l.NeBot] [m.NeBot]
theorem interior {y : Y} (h : ∀ J ∈ 𝓝 y,∃ K ⊆ J,IsCompact K ∧ Nonempty (P.Attains bg K))
    (hs : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1) :
    Tendsto P.point m (L.interiorFilter bg y) := by
  rintro s ⟨J,hJ,d,hA⟩
  obtain ⟨K,hK,hc,⟨T⟩⟩ := h J hJ
  obtain ⟨A,hA,⟨S⟩⟩ := (hA.and (T.tested hc hK d (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩)).exists
  change ∀ᶠ x in m,P.point x ∈ s
  filter_upwards [S.same_point,(S.core _ ⟨one_pos,le_rfl⟩ hs).eventually (hA S.family S.inputs)] with x hx ht
  exact hx ▸ ht
theorem Attains.whole_limit {D : Tree n Y (n+1)} (h : P.Attains bg K) (hk : IsCompact K) (hj : K ⊆ J)
    (hp : 2 ≤ p) (ha : ∀ᶠ A in atTop,L.LimitAll k A bg J D le_rfl)
    (hs : ∀ᶠ A in atTop,∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p (Fin.last n)) :
    Tendsto (D.root ∘ P.point - D.centerValue ∘ P.ord) m (𝓝 0) := by
  obtain ⟨A,⟨T⟩,ha,hs⟩ := ((h.tested hk hj k ⟨hp,le_rfl⟩).and (ha.and hs)).exists
  exact T.concentration (ha T.family T.inputs).whole (T.zone _ hs)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TargetRecovery
section -- module Hilbert16.Flags.TestReach
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {P : L.TargetFamily m B (Y := Y)}
public structure Reaches (P : L.TargetFamily m B (Y := Y)) (bg : Fin (n+1) → Y → ℂ) (x : β) (y v : Y) : Prop where
  target : ∀ i,L.dep i → bg i (P.ord x) = P.background x i (P.place x)
  center : ∀ i,L.dep i → bg i y = P.background x i (P.place x).re
  speed : ∀ i,L.dep i → HasDerivAt (fun t : ℝ => P.background x i t) (fderiv ℂ (bg i) y v) (P.place x).re
lemma Reaches.matches {x : β} {y v : Y} (h : P.Reaches bg x y v) {F : ℂ → Y}
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y)
    (ht : F (P.place x) = P.ord x) (hc : F (P.place x).re = y) (hd : HasDerivAt F v (↑(P.place x).re:ℂ)) :
    L.Matches (fun i => bg i ∘ F) (P.background x) (P.place x) := by
  refine ⟨fun i hi => (congrArg _ ht).trans (h.target i hi),fun i hi => (congrArg _ hc).trans (h.center i hi),?_⟩
  intro i hi
  refine ⟨_,?_,h.speed i hi⟩
  have hs := (hg i hi).differentiableAt.hasFDerivAt
  rw [← hc] at hs
  have he := (hs.comp_hasDerivAt _ hd).comp_ofReal
  rw [hc] at he
  exact he
public structure CompactTests (P : L.TargetFamily m B (Y := Y)) (bg : Fin (n+1) → Y → ℂ) (K : Set Y) where
  path : β → ℂ → Y
  analytic : ∀ x z,AnalyticAt ℂ (path x) z
  real : ∀ᶠ x in m,∀ i,L.dep i → ∀ t : ℝ,(bg i (path x t)).im = 0
  control : ∃ M,∀ᶠ x in m,∀ d,L.Holo d M (fun j => bg j ∘ path x)
  confined : ∃ δ > 0,∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ δ → path x z ∈ K
  same : ∀ᶠ x in m,L.Matches (fun i => bg i ∘ path x) (P.background x) (P.place x) ∧ path x (P.place x) = P.ord x
public def CompactTests.attains (F : P.CompactTests bg K) : P.Attains bg K := by
  classical
  let good := fun x => ∀ i,L.dep i → ∀ t : ℝ,(bg i (F.path x t)).im = 0
  let b := fun x => if good x then (fun i => bg i ∘ F.path x) else 0
  have he : ∀ᶠ x in m,b x = (fun i => bg i ∘ F.path x) := F.real.mono fun _ hx => if_pos hx
  refine ⟨b,uncurry F.path,?_,?_,?_,?_⟩
  · intro x i hi t
    by_cases hx : good x
    · rw [show b x = _ from if_pos hx]
      exact hx _ hi t
    rw [show b x = 0 from if_neg hx]
    rfl
  · intro d
    obtain ⟨M,hM⟩ := F.control
    exact ⟨M,(hM.and he).mono fun _ h => h.2.symm ▸ h.1 d⟩
  · obtain ⟨δ,hd,hm⟩ := F.confined
    refine ⟨δ,hd,?_⟩
    filter_upwards [hm,he] with x hx he z hz
    rw [he]
    exact ⟨hx _ hz,F.analytic _ _,fun _ _ => rfl⟩
  filter_upwards [he,F.same] with x hx he
  rw [hx]
  exact he
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TestReach
section -- module Hilbert16.Flags.ReachedTargets
noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C : ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {J K : Set (ι → ℂ)}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
public structure TargetJets (P : L.TargetFamily m B (Y := ι → ℂ))
    (bg : Fin (n+1) → (ι → ℂ) → ℂ) (Q : β → Gaussian.Request ι d) : Prop where
  pos : 0 < d
  place : ∀ᶠ x in m,(Q x).place = P.place x
  target : ∀ᶠ x in m,(Q x).target = P.ord x
  reach : ∀ᶠ x in m,P.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))
namespace TargetJets
variable (h : P.TargetJets bg Q)
include h in
lemma matched {c : ℝ} (hc : c ≠ 0) (ha : ∀ᶠ x in m,(Q x).close C)
    (hb : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q x).center)) :
    ∀ᶠ x in m,L.Matches (fun i => bg i ∘ (Q x).path y c 0) (P.background x) (P.place x) ∧
      (Q x).path y c 0 (P.place x) = P.ord x := by
  filter_upwards [h.place,h.target,h.reach,ha,hb] with x hp ht hr ha hb
  have hu : (Q x).path y c 0 (P.place x) = P.ord x := by rw [← hp,← ht]; exact (Q x).hits y c hc ha
  refine ⟨hr.matches hb hu ?_ ?_,hu⟩
  · rw [← hp];exact (Q x).first _ _
  rw [← hp];exact (Q x).speed _ _ hc h.pos
variable (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include ht hg hs
lemma control :
    ∃ M,∀ᶠ x in m,∀ A,L.Holo A M (fun i => bg i ∘ (Q x).path y 1 0) := by
  obtain ⟨M,hM⟩ := (finite_range (fun i => ‖bg i (lift y)‖+‖fderiv ℂ (bg i) (lift y)‖+1)).bddAbove
  have hf : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → AnalyticAt ℂ (bg i) w ∧
      ‖bg i w‖ ≤ M ∧ ‖fderiv ℂ (bg i) w‖ ≤ M := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · have ha := hg i hi
      have hu := hM (mem_range_self i)
      have hv : ‖bg i (lift y)‖ < M := by linarith [norm_nonneg (fderiv ℂ (bg i) (lift y))]
      have hw : ‖fderiv ℂ (bg i) (lift y)‖ < M := by linarith [norm_nonneg (bg i (lift y))]
      filter_upwards [ha.eventually_analyticAt,ha.continuousAt.tendsto.norm.eventually_le_const hv,
        ha.fderiv.continuousAt.tendsto.norm.eventually_le_const hw] with w ha hu hv _ using ⟨ha,hu,hv⟩
    exact .of_forall fun _ hj => (hi hj).elim
  refine ⟨M,?_⟩
  filter_upwards [ht.in_strip hs,ht.in_strip hf,ht.bounded_speed] with x hs hf hp A
  refine ⟨fun z hz i hi => (hf z hz.2.le i hi).1.comp ((Q x).analytic _ _ _ z),?_,
    fun z hz i hi => (hf z hz.2.le i hi).2.1,?_⟩
  · intro z hz i hi
    simp only [comp_apply,(Q x).symmetric]
    exact hs z hz.2.le i hi
  intro z hz i hi
  have hd := ((hf z hz.2.le i hi).1.differentiableAt.hasFDerivAt.comp_hasDerivAt _ ((Q x).deriv y 1 0 z)).deriv
  rw [hd]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hp z hz.2.le))).trans (hf z hz.2.le i hi).2.2
include h in
theorem attains_line (hk : K ∈ 𝓝 (lift y)) :
    ∃ S : P.Attains bg K,S.line = fun x => (Q x.1).path y 1 0 x.2 := by
  obtain ⟨M,hM⟩ := control ht hg hs
  have ha : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q x).center) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (((analytic_lift y).continuousAt.tendsto.comp ht.value).eventually (hg i hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  have hr : ∀ᶠ x in m,∀ i,L.dep i → ∀ t : ℝ,(bg i ((Q x).path y 1 0 t)).im = 0 :=
    hM.mono fun _ hh i hi t => (hh (-t)).real (real_mem_window (by linarith)) i hi
  let S : P.CompactTests bg K :=
    ⟨fun x => (Q x).path y 1 0,fun x z => (Q x).analytic _ _ _ z,hr,⟨M,hM⟩,⟨1,one_pos,ht.in_strip hk⟩,
      h.matched one_ne_zero ht.accurate ha⟩
  exact ⟨S.attains,rfl⟩
include h in
theorem attains (hk : K ∈ 𝓝 (lift y)) : Nonempty (P.Attains bg K) :=
  let ⟨S,_⟩ := h.attains_line ht hg hs hk
  ⟨S⟩
include h in
theorem interior [l.NeBot] [m.NeBot]
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1) :
    Tendsto P.point m (L.interiorFilter bg (lift y)) := by
  refine TargetFamily.interior (fun J hJ => ?_) hc
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hJ
  exact ⟨_,(Metric.closedBall_subset_ball (half_lt_self he)).trans hε,
    isCompact_closedBall _ _,h.attains ht hg hs (Metric.closedBall_mem_nhds _ (half_pos he))⟩
end TargetJets
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.ReachedTargets
section -- module Hilbert16.Flags.DependentPoint
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (bg : Fin (n+1) → Y → ℂ) {a : α} {z : ℂ}
public def regenerated (i : Fin (n+1)) (w : Point n Y) : ℂ :=
  if L.dep i then Complex.exp ((∑ j,(L.coeff i j : ℂ) * (if j < i then regenerated j w else 0)) + bg i w.2)
  else w.1 i
termination_by i.val
public def rebuild (w : Point n Y) : Point n Y := (fun i => L.regenerated bg i w,w.2)
lemma regenerated_free {i : Fin (n+1)} (hi : ¬ L.dep i) (w : Point n Y) : L.regenerated bg i w = w.1 i := by
  rw [regenerated,if_neg hi]
lemma regenerated_dep {i : Fin (n+1)} (hi : L.dep i) (w : Point n Y) :
    L.regenerated bg i w = Complex.exp ((∑ j,(L.coeff i j : ℂ) * L.regenerated bg j w) + bg i w.2) := by
  rw [regenerated,if_pos hi]
  refine congrArg (fun u => Complex.exp (u+bg i w.2)) (Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hj : L.coeff i j = 0
  · simp [hj]
  rw [if_pos ((L.coeff_le_child hj).trans_lt (L.child_lt hi))]
public def Balanced (w : Point n Y) : Prop := ∀ i,L.dep i →
  w.1 i = Complex.exp ((∑ j,(L.coeff i j : ℂ) * w.1 j) + bg i w.2)
theorem rebuild_balanced (w : Point n Y) : L.Balanced bg (L.rebuild bg w) :=
  fun _ hi => L.regenerated_dep bg hi w
lemma Balanced.unique {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {w v : Point n Y} (hw : L.Balanced bg w) (hv : L.Balanced bg v)
    (he : w.2 = v.2) (hf : ∀ i,¬ L.dep i → w.1 i = v.1 i) : w = v := by
  refine Prod.ext (funext fun i => ?_) he
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · rw [hw _ hi,hv _ hi,he]
      refine congrArg (fun s => Complex.exp (s+bg i v.2)) (Finset.sum_congr rfl (fun j _ => ?_))
      by_cases hj : L.coeff i j = 0
      · simp [hj]
      rw [ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hi))]
    exact hf i hi
lemma Balanced.fixed {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {w : Point n Y} (hw : L.Balanced bg w) : L.rebuild bg w = w :=
  (L.rebuild_balanced bg w).unique hw rfl (fun _ hi => L.regenerated_free bg hi w)
public def jointPoint (a : α) (w : ℂ × Y) : Point n Y := (fun i => Complex.exp (L.jointPath a bg i w),w.2)
lemma joint_balanced (a : α) (w : ℂ × Y) : L.Balanced bg (L.jointPoint bg a w) :=
  fun _ hi => congrArg Complex.exp (congrFun (L.jointPath_dep hi) w)
lemma joint_rebuild (a : α) (z : ℂ) (y v : Y) :
    L.rebuild bg ((L.jointPoint bg a (z,y)).1,v) = L.jointPoint bg a (z,v) := by
  refine (L.rebuild_balanced _ _).unique (L.joint_balanced bg _ _) rfl (fun i hi => ?_)
  simp only [rebuild,L.regenerated_free bg hi,jointPoint,L.jointPath_free hi (fun _ _ => 0),comp_apply]
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {w : Point n Y}
theorem regenerated_analytic (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2) (i : Fin (n+1)) :
    AnalyticAt ℂ (L.regenerated bg i) w := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hd : L.dep i
    · rw [funext (L.regenerated_dep bg hd)]
      refine ((Finset.analyticAt_fun_sum _ (fun j _ => ?_)).add ((hg _ hd).comp_of_eq analyticAt_snd rfl)).cexp
      by_cases hj : L.coeff i j = 0
      · simp only [hj,ofReal_zero,zero_mul];exact analyticAt_const
      exact analyticAt_const.mul (ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hd)))
    rw [funext (L.regenerated_free bg hd)]
    exact ((ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
theorem rebuild_analytic (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2) : AnalyticAt ℂ (L.rebuild bg) w :=
  (AnalyticAt.pi (L.regenerated_analytic bg hg)).prod analyticAt_snd
theorem jointPoint_analytic {v : Y} {b : Fin (n+1) → ℂ → ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) v) (hf : ∀ j,¬L.dep j → AnalyticAt ℂ (L.path a b j) z) :
    AnalyticAt ℂ (L.jointPoint bg a) (z,v) :=
  (AnalyticAt.pi fun _ => (L.jointPath_analytic (fun j _ => hg j) (fun j _ => hf j)).cexp).prod analyticAt_snd
theorem TargetFamily.Reaches.point {β : Type} {m : Filter β} {B : ℝ} {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {P : L.TargetFamily m B (Y := Y)}
    {x : β} {y v : Y} (h : P.Reaches bg x y v) : P.point x = L.jointPoint bg (P.anchor x) (P.place x,P.ord x) :=
  Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at h.target i).symm) rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DependentPoint
section -- module Hilbert16.Flags.DependentTangent
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (v : Point n Y)
public def flow (i : Fin (n+1)) (w : Point n Y) : ℂ :=
  if L.dep i then w.1 i * ((∑ j,(L.coeff i j : ℂ) * (if j < i then flow j w else 0)) +
    fderiv ℂ (bg i) w.2 v.2) else v.1 i
termination_by i.val
public def lifted (w : Point n Y) : Point n Y := (fun i => L.flow bg v i w,v.2)
lemma flow_free {i : Fin (n+1)} (hi : ¬ L.dep i) (w : Point n Y) : L.flow bg v i w = v.1 i := by
  rw [flow,if_neg hi]
lemma flow_dep {i : Fin (n+1)} (hi : L.dep i) (w : Point n Y) :
    L.flow bg v i w = w.1 i * ((∑ j,(L.coeff i j : ℂ) * L.flow bg v j w) + fderiv ℂ (bg i) w.2 v.2) := by
  rw [flow,if_pos hi]
  refine congrArg (fun u => w.1 i * (u+fderiv ℂ (bg i) w.2 v.2)) (Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hj : L.coeff i j = 0
  · simp [hj]
  rw [if_pos ((L.coeff_le_child hj).trans_lt (L.child_lt hi))]
variable {w : Point n Y} (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2)
include hg
theorem regenerated_flow (i : Fin (n+1)) :
    fderiv ℂ (L.regenerated bg i) w v = L.flow bg v i (L.rebuild bg w) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hd : L.dep i
    · have hc := ((hg _ hd).differentiableAt.hasFDerivAt.comp w (hasFDerivAt_snd (𝕜 := ℂ)))
      have ht := ((HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        ((L.regenerated_analytic bg hg j).differentiableAt.hasFDerivAt.const_mul (L.coeff i j:ℂ)))).add hc).cexp
      have he := funext (L.regenerated_dep bg hd)
      rw [L.flow_dep bg v hd]
      change _ = L.regenerated bg i w * (_ + _)
      rw [he]
      have hv := DFunLike.congr_fun ht.fderiv v
      simp only [smul_apply,smul_eq_mul,add_apply,sum_apply,ContinuousLinearMap.comp_apply] at hv
      refine hv.trans ?_
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : L.coeff i j = 0
      · simp [hj]
      rw [ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hd))]
    rw [funext (L.regenerated_free bg hd),L.flow_free bg v hd]
    let p := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ _ Y)
    exact DFunLike.congr_fun p.fderiv v
theorem rebuild_flow : fderiv ℂ (L.rebuild bg) w v = L.lifted bg v (L.rebuild bg w) := by
  have h := (hasFDerivAt_pi.mpr (fun j => (L.regenerated_analytic bg hg j).differentiableAt.hasFDerivAt)).prodMk
    (hasFDerivAt_snd (𝕜 := ℂ))
  refine (DFunLike.congr_fun h.fderiv v).trans (Prod.ext (funext fun j => ?_) rfl)
  exact L.regenerated_flow bg v hg j
omit hg in
public def forced (F : Point n Y → ℂ) (z : Point n Y) := fderiv ℂ F z (L.lifted bg v z)
theorem forced_eq {F : Point n Y → ℂ} (hF : DifferentiableAt ℂ F (L.rebuild bg w)) :
    fderiv ℂ (F ∘ L.rebuild bg) w v = L.forced bg v F (L.rebuild bg w) := by
  rw [fderiv_comp w hF (L.rebuild_analytic bg hg).differentiableAt,ContinuousLinearMap.comp_apply,L.rebuild_flow bg v hg]
  rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DependentTangent
section -- module Hilbert16.Flags.CoreValue
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type} {Y X : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def CoreLimit (F : Point n Y → ℂ) (g : Y → ℂ) :=
  AnalyticAt ℂ g y ∧ (∀ᶠ w in L.interiorFilter bg y, AnalyticAt ℂ F w) ∧
    Tendsto F (L.interiorFilter bg y) (𝓝 (g y))
public def CoreValue (F : Point n Y → ℂ) (g : Y → ℂ) := ∀ᶠ u in 𝓝 y, L.CoreLimit bg u F g
variable {L bg y} {D : Tree n Y (n+1)} {J : Set Y} {e : Exponent (n+1)}
theorem Certified.coreValue (h : L.Certified bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y)
    (ha : ∀ᶠ A in atTop, L.OuterAll A bg J D.root) :
    L.CoreValue bg y (D.root / powerFn e) (D.array e.toList) := by
  filter_upwards [eventually_eventually_nhds.mpr hj] with u hu
  have hh : ∀ᶠ x in L.ambient bg u, AnalyticAt ℂ D.root x := ⟨J,hu,ha⟩
  exact ⟨h.legal.analytic_array _ _ (mem_of_mem_nhds hu),
    (hh.filter_mono (L.interiorFilter_le _ _)).mono fun _ hx => hx.div (analytic_powerFn _ e) (Complex.exp_ne_zero _),
    h.interior_limit hv hu⟩
variable [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
theorem CoreValue.map [CompleteSpace Y] {F : Point n Y → ℂ} {g : Y → ℂ}
    {k : X → Y} (h : L.CoreValue bg (k x) F g) (hk : AnalyticAt ℂ k x) :
    L.CoreValue (fun i => bg i ∘ k) x (F ∘ Prod.map id k) (g ∘ k) := by
  filter_upwards [hk.eventually_analyticAt,hk.continuousAt.tendsto.eventually h] with u hk hu
  have ht := L.interiorFilter_map bg hk
  refine ⟨hu.1.comp hk,?_,hu.2.2.comp ht⟩
  filter_upwards [ht.eventually hu.2.1,(L.interiorFilter_snd _ u).eventually hk.eventually_analyticAt] with w hw hh
  exact hw.comp_of_eq (analyticAt_fst.prod (hh.comp_of_eq analyticAt_snd rfl)) rfl
variable [LocallyCompactSpace X] {S : Set X} [CompactSpace S]
lemma compact_interior {P : Point n (Y × X) → Prop}
    (h : ∀ t ∈ S, ∀ᶠ u in L.interiorFilter (liftBG bg X) (y,t), P u) :
    ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, P (append (w,t)) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have ha : ∀ᶠ z in (L.interiorFilter bg y) ×ˢ 𝓝ˢ S, P (append z) :=
    hs.mem_prod_nhdsSet_of_forall fun t ht => (L.interiorFilter_append bg y t).eventually (h t ht)
  exact eventually_prod_principal_iff.mp (ha.filter_mono (Filter.prod_mono le_rfl principal_le_nhdsSet))
public def coreTrace (F : Point n (Y × X) → ℂ) (w : Point n Y) (t : X) := F (append (w,t))
variable {F : Point n (Y × X) → ℂ} {g : Y × X → ℂ}
  (h : ∀ t ∈ S, L.CoreLimit (liftBG bg X) (y,t) F g)
include h
omit [LocallyCompactSpace X] [CompactSpace S] in
lemma CoreLimit.base : AnalyticOnNhd ℂ (fun t => g (y,t)) S :=
  fun _ ht => (h _ ht).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
lemma CoreLimit.trace : ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, AnalyticAt ℂ (F ∘ append) (w,t) := by
  filter_upwards [compact_interior (fun t ht => (h t ht).2.1)] with w hw t ht
  have ha : AnalyticAt ℂ (append : Point n Y × X → Point n (Y × X)) (w,t) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  exact (hw _ ht).comp_of_eq ha rfl
lemma CoreLimit.fiber : ∀ᶠ w in L.interiorFilter bg y, AnalyticOnNhd ℂ (coreTrace F w) S :=
  (CoreLimit.trace h).mono fun _ hw _ ht => (hw _ ht).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
theorem CoreLimit.uniform : Tendsto (fun w => pool S (coreTrace F w)) (L.interiorFilter bg y)
    (𝓝 (pool S (fun t => g (y,t)))) := by
  have ha := CoreLimit.base h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : ∀ᶠ w in L.interiorFilter bg y, ∀ t ∈ S, ‖coreTrace F w t - g (y,t)‖ ≤ ε/2 := by
    apply compact_interior (P := fun z => ‖F z - g (y,z.2.2)‖ ≤ ε/2)
    intro t ht
    have hb := (ha _ ht).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (L.interiorFilter_snd (liftBG bg X) (y,t)))
    have hh := ((h t ht).2.2.sub hb).norm
    change Tendsto _ _ (𝓝 ‖g (y,t) - g (y,t)‖) at hh
    rw [sub_self,norm_zero] at hh
    exact hh.eventually_le_const (half_pos he)
  filter_upwards [CoreLimit.fiber h,ht] with w hw ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
  have hg {g : X → ℂ} (hg : AnalyticOnNhd ℂ g S) : pool S g t = g t.val :=
    ODE.substitute_apply (fun u : S => (hg _ u.property).continuousAt) t
  rw [ContinuousMap.sub_apply,hg hw,hg ha]
  exact ht _ t.property
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CoreValue
section -- module Hilbert16.Flags.CoreSolve
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : ℂ)
  (F : Point n (Y × ℂ) → ℂ) (g : Y × ℂ → ℂ)
public structure CoreSolution where
  value : Point n Y → ℂ
  center : Y → ℂ
  radius : ℝ
  pos : 0 < radius
  base : center y = b
  admitted : L.CoreValue bg y value center
  solves : ∀ᶠ u in 𝓝 y, ∀ᶠ w in L.interiorFilter bg u, Simple b radius (coreTrace F w) (value w)
  central : ∀ᶠ u in 𝓝 y, Simple b radius (fun t => g (u,t)) (center u)
variable {L bg y b F g}
lemma CoreValue.at_base {F : Point n Y → ℂ} {g : Y → ℂ} (h : L.CoreValue bg y F g) : L.CoreLimit bg y F g :=
  (show ∀ᶠ t in 𝓝 y,L.CoreLimit bg t F g from h).self_of_nhds
theorem CoreValue.solve (h : L.CoreValue (liftBG bg ℂ) (y,b) F g)
    (hz : g (y,b) = 0) (hd : deriv (fun t => g (y,t)) b ≠ 0) : Nonempty (L.CoreSolution bg y b F g) := by
  let P := fun u t => L.CoreLimit (liftBG bg ℂ) (u,t) F g
  obtain ⟨R,hR,hj⟩ := near_disc h
  have ha : ∀ᶠ u in 𝓝 y, ∀ t ∈ closedBall b R, P u t := uniform (closedBall b R) hj
  have hs : ∀ᶠ u in 𝓝 y, ∀ t ∈ sphere b R, P u t :=
    ha.mono fun _ hu t ht => hu t (sphere_subset_closedBall ht)
  obtain ⟨Q⟩ := solver (CoreLimit.base ha.self_of_nhds) hz hd hR
  let v := fun w => pool (sphere b R) (coreTrace F w)
  let c := fun u => pool (sphere b R) (fun t => g (u,t))
  have hc : ∀ᶠ u in 𝓝 y, AnalyticAt ℂ c u := hs.mono fun _ hu => analytic _ (fun t ht => (hu _ ht).1)
  have ht := hc.self_of_nhds.continuousAt.tendsto
  have hq : ∀ᶠ u in 𝓝 y, AnalyticAt ℂ Q.v (c u) := ht.eventually Q.analytic.eventually_analyticAt
  refine ⟨⟨Q.v ∘ v,Q.v ∘ c,Q.r,Q.pos,Q.value,?_,?_,?_⟩⟩
  · filter_upwards [hs,hc,hq] with u hs hc hq
    have hv : Tendsto v (L.interiorFilter bg u) (𝓝 (c u)) := CoreLimit.uniform hs
    refine ⟨hq.comp hc,?_,hq.continuousAt.tendsto.comp hv⟩
    filter_upwards [hv.eventually hq.eventually_analyticAt,CoreLimit.trace hs] with w hq hw
    have ha : AnalyticAt ℂ v w := analytic (sphere b R) hw
    exact hq.comp ha
  · filter_upwards [hs,ha,ht.eventually (eventually_eventually_nhds.mpr Q.solves)] with u hs ha hu
    filter_upwards [(CoreLimit.uniform hs).eventually hu,CoreLimit.fiber ha] with w hw ha
    exact hw _ ha rfl
  filter_upwards [ha,ht.eventually Q.solves] with u ha hu
  exact hu _ (CoreLimit.base ha) rfl
variable (s : L.CoreSolution bg y b F g)
theorem CoreSolution.unique : ∀ᶠ x in (L.interiorFilter bg y) ×ˢ 𝓝 b,
    F (append x) = 0 ↔ s.value x.1 = x.2 := by
  filter_upwards [tendsto_fst.eventually s.solves.self_of_nhds,tendsto_snd.eventually (ball_mem_nhds b s.pos)] with x hv ht
  change coreTrace F x.1 x.2 = 0 ↔ _
  exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun h => h ▸ hv.zero⟩
theorem CoreSolution.eval {V : Point n (Y × ℂ) → ℂ} {v : Y × ℂ → ℂ}
    (h : L.CoreValue (liftBG bg ℂ) (y,b) V v) :
    L.CoreValue bg y (V ∘ insertArg s.value) (v ∘ graphArg s.center) := by
  have ha := s.admitted.at_base.1.continuousAt.tendsto
  rw [s.base] at ha
  filter_upwards [(tendsto_id.prodMk_nhds ha).eventually h,s.admitted] with u hh hu
  have ht := (L.interiorFilter_append bg u (s.center u)).comp (tendsto_id.prodMk hu.2.2)
  refine ⟨hh.1.comp_of_eq (analyticAt_id.prod hu.1) rfl,?_,hh.2.2.comp ht⟩
  filter_upwards [ht.eventually hh.2.1,hu.2.1] with w hw ha
  exact hw.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.prod ha)) rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CoreSolve
section -- module Hilbert16.Flags.NearAverage
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i : Fin (n+1)} {S : Set X} {Q : Filter (β × ℂ)}
lemma wide_narrow (S : Set X) {k : ℕ} {P : (β × X) × ℂ → Prop}
    (hh : ∀ᶠ x in (T.wide S).narrow i k, P x) : ∀ᶠ x in T.narrow i k, ∀ t ∈ S, P (pack x t) := by
  change ∀ᶠ ε in 𝓝[>] (0:ℝ), _
  filter_upwards [hh] with ε hε
  exact (T.every_wide S (O := T.collar i ε)).mp hε
public structure AtJoin (i : Fin (n+1)) (Q : Filter (β × ℂ)) : Prop where
  upper : ∀ δ ∈ Ioc (0:ℝ) 1, Q ≤ T.points 0 (T.active i δ)
  lower : ∀ δ ∈ Ioc (0:ℝ) 1, Q ≤ T.points 0 (T.active (prev i) δ)
lemma narrow_join [m.NeBot] (i) : T.AtJoin i (T.narrow i 0) :=
  ⟨fun _ hd _ h => (T.collar_active i 0 hd).mono (fun _ he => he h),fun _ hd => T.narrow_child i 0 hd⟩
lemma flank_atJoin [m.NeBot] (i k) : T.AtJoin i (T.flank i k) :=
  ⟨fun _ hd => (T.flank_active i k hd).trans (T.later (Nat.zero_le k)),
    fun _ hd => (T.flank_child_active i k hd).trans (T.later (Nat.zero_le k))⟩
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Tree n (Y × X) q} {h : q ≤ n+1} {hq : q+1 ≤ n+1}
lemma active_joint_average [CompactSpace S] (M : C(S,ℂ) →L[ℂ] ℂ)
    (hj : (T.wide S).ActiveJointRows (pairOrd ord) D h) : T.ActiveJointRows ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    exact ⟨hj.1.mono (fun _ hh => T.active_joint_mean M hh),fun t => ih t (hj.2 t)⟩
variable [NormedSpace ℂ Y] [NormedSpace ℂ X] {K : Set Y}
lemma packaged_child_join (hQ : T.AtJoin (top hq) Q) (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).ActiveJointRows (pairOrd ord) D ((Nat.le_succ _).trans hq)) :
    ∀ᶠ x in Q, ∀ t : S, T.packaged S ord D.root x t = (T.wide S).eval (pairOrd ord) D.root (pack x t.val) := by
  cases D with
  | pair f =>
    have hu := (hQ.upper 1 ⟨one_pos,le_rfl⟩).trans (T.active_zone _ _ _)
    filter_upwards [ho.mem.filter_mono hu] with x hx t
    exact CompactJet.apply S (fun u hu => (hl (Tree.sign (T.point ord x)) (ord x,u) ⟨hx,hu⟩).continuousAt) t
  | step V I H =>
    obtain ⟨δ,hd,hj⟩ := (tiny.and hv.1).exists
    exact (T.active_packaged_joint hj).filter_mono (hQ.lower _ hd)
variable [CompactSpace S] (M : C(S,ℂ) →L[ℂ] ℂ)
lemma average_tail_join {D : Tree n (Y × X) (q+1)} {d C : ℝ} (hQ : T.AtJoin (top hq) Q)
    (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0) (hj : (T.wide S).ActiveJointRows (pairOrd ord) D hq)
    (he : ∀ᶠ x in Q, ∀ t ∈ S, ‖(T.wide S).sideError (pairOrd ord) D hq d (pack x t)‖ ≤ Real.exp (C-d*T.re (top hq) x)) :
    ∀ᶠ x in Q, ‖T.sideError ord (D.average M) hq d x‖ ≤ Real.exp (‖M‖+C-d*T.re (top hq) x) := by
  cases D with
  | step V I H =>
    obtain ⟨δ,hd,hu⟩ := (tiny.and hj.1).exists
    have hr := (T.active_packaged_joint hu).filter_mono (hQ.upper _ hd)
    have ht := (eventually_all_finset (I.cut d)).mpr fun t _ =>
      T.packaged_child_join hQ (hl.2 t) ho (hj.2 t)
    filter_upwards [hr,ht,he] with x hr ht he
    obtain ⟨v,hv,ht⟩ := T.averaged_cutoff M (i := top hq) (V := V) hr ht
    change ‖T.eval ord (Tree.meanRow M V) x-T.partialSum ord (top hq) (I.cut d) (fun j => Tree.average M (H j)) x‖ ≤ _
    rw [hv,add_sub_assoc,Real.exp_add]
    exact mean_norm M (Real.exp_pos _).le fun t => by rw [ht]; exact he _ t.property
variable [m.NeBot] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [Nonempty S]
theorem near_average (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).ActiveJointRows (pairOrd ord) D h) (hg : (T.wide S).NearFits (pairOrd ord) D h) :
    T.NearFits ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (hl.2 t) (hv.2 t) (hg.2.1 t),fun d => ?_⟩
    · filter_upwards [hv.1,hg.1] with δ hv hg
      exact T.active_mean_regular M ho hv hg
    obtain ⟨C,hC⟩ := hg.2.2 d
    exact ⟨‖M‖+C,T.average_tail_join M (T.narrow_join _) hl ho hv (T.wide_narrow S hC)⟩
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.NearAverage
section -- module Hilbert16.Flags.DevelopAverage
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {S : Set X} [CompactSpace S] [Nonempty S] (M : C(S,ℂ) →L[ℂ] ℂ)
  {D : Tree n (Y × X) q} {h : q ≤ n+1} {d : ℕ}
theorem SideTree.active_average (hl : D.Legal (J ×ˢ S)) (hd : L.SideTree (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D h)
    (hv : ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
        ((T.delay d).wide S).ActiveJointRows (Moving.pairOrd ord) D h) :
    L.SideTree bg J (Tree.average M D) h := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨fun K hk hc => SideFit.make fun r => ?_,fun t => ih t (hl.2 t) (hd.2 t) ?_⟩
    swap
    · filter_upwards [hv] with A hv β m _ B U p T ord W hi
      exact (hv T hi).2 t
    let i := top h
    obtain ⟨C,k,hC⟩ := (hd.1 (K ×ˢ S) (Set.prod_mono hk Subset.rfl) (hc.prod hs)).transition r
    refine ⟨‖M‖+C,d+k,?_⟩
    filter_upwards [hC,hv] with A hC hv β m _ B U p T ord W hi
    let R := T.delay d
    have he := hC _ ((hi.delay d).wide S hs)
    change ∀ᶠ x in (R.wide S).flank i k,
      ‖(R.wide S).eval (Moving.pairOrd ord) (sideTail (top h) (.step V I H) r) x‖ ≤ Real.exp (C-r*(R.wide S).re i x) at he
    rw [Moving.sideTail_eq] at he
    have hy := hi.mono hk
    have ht := R.average_tail_join M (R.flank_atJoin i k) (hl.restrict (hy.wide S hs).subset)
      (hi.delay d).band (hv T hy) (R.wide_flank S he)
    rw [← Moving.sideTail_eq] at ht
    rw [← T.delay_flank]
    exact ht
theorem Development.average [CompleteSpace Y] [IsScalarTower ℝ ℂ Y] {D : Tree n (Y × X) (n+1)}
    (hd : L.Development (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D) :
    L.Development bg J (Tree.average M D) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  obtain ⟨d,ha⟩ := hd.tests
  refine ⟨hd.legal.average M,hd.side.active_average M hd.legal (d := d) ?_,d,?_⟩
  · filter_upwards [ha] with A ha β m _ B U p T ord K hi
    exact (ha _ (hi.wide S hs)).joint
  filter_upwards [ha] with A ha β m _ B U p T ord K hi
  let R := T.delay d
  have hw := hi.wide S hs
  have h : (R.wide S).Developed (Moving.pairOrd ord) D := ha _ hw
  refine ⟨R.near_average M (hd.legal.restrict hw.subset) (hi.delay d).band h.joint h.fits,
    R.active_joint_average M h.joint,?_⟩
  rw [Tree.average_root]
  filter_upwards [(R.every_wide S (O := R.zone (Fin.last n))).mp h.hol] with x hx
  exact analytic_meanRow M hx
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DevelopAverage
section -- module Hilbert16.Flags.NearInterior
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {D : Tree n Y (n+1)} {e : Exponent (n+1)} {d : ℕ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {k : ℕ} {y : Y}
theorem NearAll.core_zero [m.NeBot] (hf : L.NearAll k A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (he : Tree.First J D e 0 d) :
    Tendsto (T.eval ord (fun x => (powerFn e x)⁻¹ * D.root x)) (T.points (k+d) (T.core (Fin.last n) 1)) (𝓝 0) := by
  let V := T.delay k
  have hv := hi.delay k
  let R := V.bands ord J D
  have hr : V.Passable R (Fin.last n) 0 [] (Moving.raw R []) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
    rw [(V.match_bands D J ord).root]
    exact Moving.NearRow.whole (hf T hi).1
  have hh : ∀ σ, V.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have ht := ((hf T hi).leaf hl hv.subset hv.band hh he).normalized (hf.expands hl hv) hr
  rw [zero_add,(V.match_bands D J ord).root] at ht
  rw [← T.delay_points]
  refine ht.2.congr' (.of_forall fun x => ?_)
  rw [Pi.mul_apply,Moving.factors_inverse (ord := ord)]
  rfl
theorem NearTree.core_recovery (h : L.NearTree bg J D le_rfl) (hv : D.Cleared J e) :
    ∃ d, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      Tendsto (T.eval ord (residualValue D e)) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  obtain ⟨d,hd⟩ := hv.erased_first le_rfl
  have hc := h.eraseAt e
  obtain ⟨k,hk⟩ := hc.fits
  refine ⟨k+d,?_⟩
  filter_upwards [hk] with A hf β m _ B U p T ord K hi
  exact (hf.core_zero hc.legal hi hd).congr' (Eventually.of_forall fun x => (residual_eq D e _).symm)
lemma NearTree.interior_residual (h : L.NearTree bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (residualValue D e) (L.interiorFilter bg y) (𝓝 0) := by
  obtain ⟨d,hd⟩ := h.core_recovery hv
  intro s hs
  refine ⟨J,hj,d,?_⟩
  filter_upwards [hd] with A ha β m _ B U p T ord K hi
  exact (ha T hi).eventually hs
theorem NearTree.interior_limit (h : L.NearTree bg J D le_rfl) (hv : D.Cleared J e) (hj : J ∈ 𝓝 y) :
    Tendsto (D.root / powerFn e) (L.interiorFilter bg y) (𝓝 (D.array e.toList y)) := by
  have ht := (h.legal.analytic_array e.toList _ (mem_of_mem_nhds hj)).continuousAt.tendsto.comp (L.interiorFilter_snd bg y)
  have hu := (h.interior_residual hv hj).add ht
  rw [zero_add] at hu
  exact hu.congr' (.of_forall fun _ => sub_add_cancel _ _)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.NearInterior
section -- module Hilbert16.Flags.LocalResolved
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public structure Resolved (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  signed : L.Development bg J D
  clean : D.Clean
public def LocalResolved (D : Tree n Y (n+1)) := ∃ J ∈ 𝓝 y, L.Resolved bg J D
variable {L bg y} {J K : Set Y} {D E : Tree n Y (n+1)} {G : I → Tree n Y (n+1)}
lemma Resolved.restrict (h : L.Resolved bg J D) (hk : K ⊆ J) : L.Resolved bg K D :=
  ⟨h.signed.restrict hk,h.clean⟩
lemma Resolved.analytic_center (h : L.Resolved bg J D) : AnalyticOnNhd ℂ D.centerValue J := by
  rw [Tree.center_array]
  exact h.signed.legal.analytic_array _
theorem Development.interior_hol (h : L.Development bg J D) (hj : J ∈ 𝓝 y) :
    ∀ᶠ w in L.interiorFilter bg y, AnalyticAt ℂ D.root w := by
  obtain ⟨k,hk⟩ := h.tests
  refine ⟨J,hj,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  have hh := (ha T hi).hol
  rw [T.delay_points,add_zero] at hh
  exact hh.filter_mono (T.core_zone _ _ ⟨one_pos,le_rfl⟩)
theorem Resolved.limit (h : L.Resolved bg J D) (hj : J ∈ 𝓝 y) : L.CoreLimit bg y D.root D.centerValue := by
  refine ⟨h.analytic_center _ (mem_of_mem_nhds hj),h.signed.interior_hol hj,?_⟩
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  have hh := h.signed.tree.interior_limit he.cleared hj
  rw [← Tree.center_array] at hh
  exact hh.congr' (.of_forall fun _ => by simp [powerFn])
lemma LocalResolved.core (h : L.LocalResolved bg y D) : L.CoreValue bg y D.root D.centerValue :=
  (eventually_eventually_nhds.mpr h.choose_spec.1).mono fun _ hj => h.choose_spec.2.limit hj
theorem Resolved.operation [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.Resolved bg J (G i)) (hc : IsCompact J) (ha : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.Resolved bg J (Tree.operation G (fun i => (h i).clean) F) :=
  ⟨Development.operation (fun i => (h i).signed) _ hc ha,Tree.operation_clean _ _ _⟩
lemma Resolved.atom [IsScalarTower ℝ ℂ Y] {e : Exponent (n+1)} (he : 0 ≤ e)
    {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) : L.Resolved bg J (Tree.atom le_rfl e g) :=
  ⟨Development.atom _ hg,Tree.clean_atom _ he _⟩
lemma compact_refine {Z : Type} [TopologicalSpace Z] [LocallyCompactSpace Z] {z : Z} {V : Set Z}
    (h : V ∈ 𝓝 z) : ∃ U ∈ 𝓝 z, IsCompact U ∧ U ⊆ V := by
  obtain ⟨S,hs,hS,hk⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr h)
  exact ⟨S,mem_interior_iff_mem_nhds.mp hS,hs,hk.trans interior_subset⟩
lemma LocalResolved.clean (h : L.LocalResolved bg y D) : D.Clean := h.choose_spec.2.clean
lemma LocalResolved.analytic_center (h : L.LocalResolved bg y D) : AnalyticAt ℂ D.centerValue y :=
  h.choose_spec.2.analytic_center _ (mem_of_mem_nhds h.choose_spec.1)
lemma LocalResolved.common [Finite I] (h : ∀ i, L.LocalResolved bg y (G i)) :
    ∃ J ∈ 𝓝 y, ∀ i, L.Resolved bg J (G i) :=
  ⟨{x | ∀ i, x ∈ (h i).choose},eventually_all.mpr (fun i => (h i).choose_spec.1),
    fun i => (h i).choose_spec.2.restrict (fun _ hu => hu i)⟩
theorem LocalResolved.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.LocalResolved bg y (G i)) (ha : AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.LocalResolved bg y (Tree.operation G (fun i => (h i).clean) F) := by
  obtain ⟨J,hj,hg⟩ := LocalResolved.common h
  have ht := (Tree.analytic_tipFeed G (fun i => (hg i).signed.legal) _ (mem_of_mem_nhds hj)).continuousAt
  let K := {t | AnalyticAt ℂ F (Tree.tipFeed G t)}
  have hk : K ∈ 𝓝 y := ht.tendsto.eventually ha.eventually_analyticAt
  obtain ⟨V,hv,hc,hs⟩ := compact_refine (inter_mem hj hk)
  exact ⟨V,hv,Resolved.operation (fun i => (hg i).restrict (hs.trans inter_subset_left)) hc (fun _ hx => (hs hx).2)⟩
theorem Resolved.division (hd : L.Resolved bg J D) (he : L.Resolved bg J E) (hc : IsCompact J) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.Resolved bg J H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  let G := fun i : Bool => if i then D else E
  have hh (i) : L.Resolved bg J (G i) := by cases i <;> assumption
  let F := fun u : Bool → ℂ => u true / u false
  have hf (y) (hy : y ∈ J) : AnalyticAt ℂ F (Tree.tipFeed G y) := by
    rw [Tree.center_feed]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) true).analyticAt _).div
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) false).analyticAt _) (hn y hy)
  refine ⟨_,Resolved.operation hh hc hf,?_,?_⟩
  · rw [Tree.operation_root]; rfl
  funext x
  rw [Tree.center_operation,comp_apply,Tree.center_feed]; rfl
theorem LocalResolved.division [LocallyCompactSpace Y] (hd : L.LocalResolved bg y D) (he : L.LocalResolved bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalResolved bg y H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  have h := he.analytic_center.continuousAt.eventually_ne hn
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 h)
  obtain ⟨V,hv,hc,hs⟩ := compact_refine hj
  obtain ⟨H,hH,hh⟩ := Resolved.division (hd.choose_spec.2.restrict (K := V) (fun _ hx => (hs hx).1))
    (he.choose_spec.2.restrict (fun _ hx => (hs hx).2.1)) hc (fun _ hx => (hs hx).2.2)
  exact ⟨H,⟨V,hv,hH⟩,hh⟩
variable [IsScalarTower ℝ ℂ Y]
theorem LocalResolved.ordinary {g : Y → ℂ} (hg : AnalyticAt ℂ g y) :
    ∃ D, L.LocalResolved bg y D ∧ D.root = g ∘ Prod.snd ∧ D.centerValue = g := by
  refine ⟨Tree.atom le_rfl 0 g,⟨_,hg.eventually_analyticAt,Resolved.atom le_rfl (fun _ hx => hx)⟩,?_,?_⟩
  · rw [Tree.atom_root]; funext x; simp [Tree.atomFn]
  simp [Tree.center_atom]
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [CompleteSpace Y] {g : X → Y} {x : X}
theorem LocalResolved.mapOrd (h : L.LocalResolved bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalResolved (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.signed.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2),h.clean.mapOrd _⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.LocalResolved
section -- module Hilbert16.Flags.ResolvedSolve
noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D H : Tree n (Y × ℂ) (n+1)}
lemma Resolved.averageDivision {r : ℝ} (hr : 0 < r) {J : Set (Y × ℂ)} (hj : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t))
    (hd : L.Resolved (liftBG bg ℂ) J D) (hh : L.Resolved (liftBG bg ℂ) J H)
    (hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0) :
    ∃ G, L.LocalResolved bg y G ∧
      (∀ u, G.root u = mean (contour b hr.le) (fun t => fiber H u t / fiber D u t)) ∧
      (∀ u, G.centerValue u = mean (contour b hr.le) (fun t => baseFiber H u t / baseFiber D u t)) := by
  let S := sphere b r
  let W := {u | ∀ t ∈ S, (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0}
  have hw : W ∈ 𝓝 y := uniform S (P := fun u t => (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0)
    fun t ht => Filter.Eventually.and (hj _ ht)
      ((hd.analytic_center _ (mem_of_mem_nhds (hj _ ht))).continuousAt.eventually_ne (hn _ ht))
  obtain ⟨V,hv,hV,hW⟩ := compact_refine hw
  have hk : V ×ˢ S ⊆ J := fun _ h => (hW h.1 _ h.2).1
  obtain ⟨G,hg,he,hf⟩ := (hh.restrict hk).division (hd.restrict hk) (hV.prod (isCompact_sphere _ _)) (fun _ h => (hW h.1 _ h.2).2)
  have : Nonempty S := ⟨⟨_,circleMap_mem_sphere b hr.le 0⟩⟩
  refine ⟨G.average (contour b hr.le),⟨V,hv,hg.signed.average _,hg.clean.average _⟩,?_,?_⟩
  · intro u; rw [Tree.average_root,he]; rfl
  intro u; rw [Tree.average_center,hf]; rfl
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] in
lemma CoreSolution.shrink (v : L.CoreSolution bg y b D.root D.centerValue) {r : ℝ} (hr : 0 < r) (hl : r ≤ v.radius) :
    (∀ᶠ w in L.interiorFilter bg y, Simple b r (fiber D w) (v.value w)) ∧
      ∀ᶠ u in 𝓝 y, Simple b r (baseFiber D u) (v.center u) := by
  have he {F : ℂ → ℂ} {a : ℂ} (ha : Simple b v.radius F a) (ht : a ∈ ball b r) : Simple b r F a :=
    ⟨ht,ha.analytic.mono (closedBall_subset_closedBall hl),ha.zero,ha.simple,
      fun _ ht => ha.unique _ (closedBall_subset_closedBall hl ht)⟩
  have hc : Tendsto v.center (𝓝 y) (𝓝 b) := by
    have ht := v.admitted.at_base.1.continuousAt.tendsto
    rw [v.base] at ht
    exact ht
  have hl := v.admitted.at_base.2.2
  rw [v.base] at hl
  exact ⟨(v.solves.self_of_nhds.and (hl.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2),
    (v.central.and (hc.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2)⟩
variable (v : L.CoreSolution bg y b D.root D.centerValue) (hd : L.LocalResolved (liftBG bg ℂ) (y,b) D)
include hd
theorem CoreSolution.evaluate (hh : L.LocalResolved (liftBG bg ℂ) (y,b) H) :
    ∃ G, L.LocalResolved bg y G ∧
      G.root =ᶠ[L.interiorFilter bg y] (fun x => fiber H x (v.value x)) ∧
      G.centerValue =ᶠ[𝓝 y] (fun u => baseFiber H u (v.center u)) := by
  let J := hd.choose ∩ hh.choose
  obtain ⟨R,hR,ht⟩ := near_disc (show J ∈ 𝓝 (y,b) from inter_mem hd.choose_spec.1 hh.choose_spec.1)
  let r := min R v.radius
  have hr : 0 < r := lt_min hR v.pos
  have hj : ∀ t ∈ closedBall b r, J ∈ 𝓝 (y,t) :=
    fun _ hu => ht _ (closedBall_subset_closedBall (min_le_left _ _) hu)
  have hc : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t) := fun _ hu => hj _ (sphere_subset_closedBall hu)
  have hD := hd.choose_spec.2.restrict (K := J) inter_subset_left
  have hH := hh.choose_spec.2.restrict (K := J) inter_subset_right
  obtain ⟨hs,ht⟩ := v.shrink hr (min_le_right _ _)
  have hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0 := fun _ hu => ht.self_of_nhds.circle hu
  let A : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun _ => 1)
  have hA : L.Resolved (liftBG bg ℂ) J A := Resolved.atom le_rfl (fun _ _ => analyticAt_const)
  have ha (x) : fiber A x = fun _ => 1 := by
    funext t; simp [fiber,A,Tree.atom_root,Tree.atomFn]
  have hb (u) : baseFiber A u = fun _ => 1 := by funext t; simp [baseFiber,A,Tree.center_atom]
  obtain ⟨P,hP,hp,hp'⟩ := Resolved.averageDivision hr hc hD hH hn
  obtain ⟨Q,hQ,hq,hq'⟩ := Resolved.averageDivision hr hc hD hA hn
  have hq₀ : Q.centerValue y ≠ 0 := by
    rw [hq',hb,ht.self_of_nhds.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
    exact div_ne_zero one_ne_zero ht.self_of_nhds.simple
  obtain ⟨G,hg,he,hf⟩ := hP.division hQ hq₀
  refine ⟨G,hg,?_,?_⟩
  · filter_upwards [hs,CoreLimit.fiber (fun t ht => hH.limit (hj t ht))] with x hs hh
    rw [he,Pi.div_apply,hp,hq,ha]
    exact hs.read hh
  have hm := uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj
  filter_upwards [ht,hm] with u ht hm
  rw [hf,Pi.div_apply,hp',hq',hb]
  exact ht.read (fun t ht => (hH.analytic_center _ (hm _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
theorem CoreSolution.represents :
    ∃ G, L.LocalResolved bg y G ∧ G.root =ᶠ[L.interiorFilter bg y] v.value ∧ G.centerValue =ᶠ[𝓝 y] v.center := by
  obtain ⟨H,hh,he,hf⟩ := LocalResolved.ordinary (L := L) (bg := liftBG bg ℂ) (y := (y,b)) analyticAt_snd
  obtain ⟨G,hg,hx,hy⟩ := v.evaluate hd hh
  simp only [fiber,he,comp_apply,append] at hx
  simp only [baseFiber,hf] at hy
  exact ⟨G,hg,hx,hy⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ResolvedSolve
section -- module Hilbert16.Flags.TraceValue
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E Z I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def TraceValue (F : Point n Y → ℂ) (g : Y → ℂ) := ∃ D, L.LocalResolved bg y D ∧
  D.root =ᶠ[L.interiorFilter bg y] F ∧ D.centerValue =ᶠ[𝓝 y] g
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
public def TraceMap (F : Point n Y → E) (g : Y → E) :=
  ∀ p : E →L[ℂ] ℂ, L.TraceValue bg y (p ∘ F) (p ∘ g)
variable {L bg y} {F G : Point n Y → ℂ} {g u : Y → ℂ}
lemma LocalResolved.germ {D : Tree n Y (n+1)} (h : L.LocalResolved bg y D) :
    L.TraceValue bg y D.root D.centerValue := ⟨D,h,.rfl,.rfl⟩
lemma TraceValue.congr (h : L.TraceValue bg y F g) (he : F =ᶠ[L.interiorFilter bg y] G) (hc : g =ᶠ[𝓝 y] u) :
    L.TraceValue bg y G u := by
  obtain ⟨D,hd,hf,hg⟩ := h
  exact ⟨D,hd,hf.trans he,hg.trans hc⟩
lemma TraceValue.analytic (h : L.TraceValue bg y F g) : AnalyticAt ℂ g y := by
  obtain ⟨D,hd,_,he⟩ := h
  exact hd.analytic_center.congr he
lemma TraceValue.limit (h : L.TraceValue bg y F g) : Tendsto F (L.interiorFilter bg y) (𝓝 (g y)) := by
  obtain ⟨D,hd,hf,hg⟩ := h
  rw [← hg.self_of_nhds]
  exact hd.core.at_base.2.2.congr' hf
theorem TraceValue.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.TraceValue bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.TraceValue bg y (u ∘ F) (u ∘ g) := by
  choose D hd hf hg using h
  have hc : Tree.tipFeed D =ᶠ[𝓝 y] g := by
    filter_upwards [eventually_all.mpr hg] with x hx
    rw [Tree.center_feed]
    exact funext hx
  rw [← hc.self_of_nhds] at ha
  refine ⟨_,LocalResolved.operation hd ha,?_,?_⟩
  · rw [Tree.operation_root]
    exact (eventually_all.mpr hf).mono fun _ h => congrArg u (funext h)
  rw [Tree.center_operation]
  exact hc.fun_comp u
lemma TraceValue.apply [LocallyCompactSpace Y] (h : L.TraceValue bg y F g) {v : ℂ → ℂ} (ha : AnalyticAt ℂ v (g y)) :
    L.TraceValue bg y (v ∘ F) (v ∘ g) := by
  let p : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  exact TraceValue.operation (F := fun x _ => F x) (g := fun x _ => g x)
    (u := v ∘ p) (fun _ => h) (ha.comp_of_eq (p.analyticAt _) rfl)
lemma TraceValue.toMap [LocallyCompactSpace Y] (h : L.TraceValue bg y F g) : L.TraceMap bg y F g := fun p => h.apply (p.analyticAt _)
lemma TraceMap.scalar (h : L.TraceMap bg y F g) : L.TraceValue bg y F g := h (ContinuousLinearMap.id ℂ ℂ)
theorem TraceMap.pi [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.TraceValue bg y (fun x => F x i) (fun x => g x i)) :
    L.TraceMap bg y F g := fun p => TraceValue.operation h (p.analyticAt _)
variable [NormedAddCommGroup Z] [NormedSpace ℂ Z] {V : Point n Y → E} {v : Y → E}
lemma TraceMap.map (h : L.TraceMap bg y V v) (p : E →L[ℂ] Z) :
    L.TraceMap bg y (p ∘ V) (p ∘ v) := fun q => h (q.comp p)
lemma TraceValue.ordinary [IsScalarTower ℝ ℂ Y] (ha : AnalyticAt ℂ g y) :
    L.TraceValue bg y (g ∘ Prod.snd) g := by
  obtain ⟨D,hd,he,hf⟩ := LocalResolved.ordinary (L := L) (bg := bg) ha
  rw [← he,← hf]
  exact hd.germ
variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {x : X} {r : X → Y}
theorem TraceValue.pull (h : L.TraceValue bg (r x) F g) (ha : AnalyticAt ℂ r x) :
    L.TraceValue (fun i => bg i ∘ r) x (F ∘ Prod.map id r) (g ∘ r) := by
  obtain ⟨D,hd,he,hf⟩ := h
  refine ⟨D.mapOrd r,hd.mapOrd ha,?_,?_⟩
  · rw [Tree.mapOrd_root]
    exact he.comp_tendsto (L.interiorFilter_map bg ha)
  rw [Tree.mapOrd_center]
  exact hf.comp_tendsto ha.continuousAt.tendsto
theorem TraceMap.pull (h : L.TraceMap bg (r x) V v) (ha : AnalyticAt ℂ r x) :
    L.TraceMap (fun i => bg i ∘ r) x (V ∘ Prod.map id r) (v ∘ r) := fun p => (h p).pull ha
end Hilbert16.Flags.Layout
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
variable {b : ℂ} {r : ℝ}
private lemma _h88642_kernel_ne_zero (hr : 0 < r) {t : ℂ} (ht : t ∈ sphere b r) : (t-b)^2 ≠ 0 := by
  refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
  rintro rfl
  exact hr.ne' (ht.symm.trans (dist_self _))
private lemma _h88642_mean_derivative (hr : 0 < r) {H : ℂ → ℂ} (hh : AnalyticOnNhd ℂ H (closedBall b r)) :
    mean (contour b hr.le) (fun t => H t / (t-b)^2) = deriv H b := by
  have hc : ContinuousOn (fun t => H t / (t-b)^2) (sphere b r) :=
    (hh.continuousOn.mono sphere_subset_closedBall).div ((continuous_id.sub continuous_const).pow 2).continuousOn
      (fun _ ht => _h88642_kernel_ne_zero hr ht)
  rw [mean_eq _ hc]; unfold RootContour.integral
  have he : (fun t => H t / (t-b)^2) = (fun t => (1 / (t-b)^2) • H t) := by
    funext t; rw [smul_eq_mul,one_div,div_eq_mul_inv,mul_comm]
  rw [he,hh.differentiableOn.deriv_eq_smul_circleIntegral hr,inv_smul_smul₀]
  exact Complex.two_pi_I_ne_zero
theorem TraceValue.derivative {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ}
    (h : L.TraceValue (liftBG bg ℂ) (y,b) F g) :
    L.TraceValue bg y (fun w => deriv (fun t => F (append (w,t))) b)
      (fun u => deriv (fun t => g (u,t)) b) := by
  obtain ⟨D,⟨J,hJ,hD⟩,hf,hg⟩ := h
  obtain ⟨r,hr,hj⟩ := near_disc hJ
  let H : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun u => (u.2-b)^2)
  have hH : L.Resolved (liftBG bg ℂ) J H :=
    Resolved.atom le_rfl (fun _ _ => (analyticAt_snd.sub analyticAt_const).pow 2)
  have hx (x) : fiber H x = fun t => (t-b)^2 := by
    funext t; simp [fiber,H,Tree.atom_root,Tree.atomFn,append]
  have hy (u) : baseFiber H u = fun t => (t-b)^2 := by funext t; simp [baseFiber,H,Tree.center_atom]
  have hn : ∀ t ∈ sphere b r, H.centerValue (y,t) ≠ 0 := by
    intro t ht
    change baseFiber H y t ≠ 0
    rw [hy]; exact _h88642_kernel_ne_zero hr ht
  obtain ⟨P,hP,hp,hp'⟩ := Resolved.averageDivision hr (fun _ ht => hj _ (sphere_subset_closedBall ht)) hH hD hn
  refine ⟨P,hP,?_,?_⟩
  · filter_upwards [CoreLimit.fiber (fun t ht => hD.limit (hj t ht)),nested_eventual (hf.comp_tendsto (L.interiorFilter_append bg y b))] with w ha he
    change AnalyticOnNhd ℂ (fiber D w) _ at ha
    rw [hp,hx,_h88642_mean_derivative hr ha]
    exact Filter.EventuallyEq.deriv_eq he
  rw [nhds_prod_eq] at hg
  filter_upwards [uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj,nested_eventual hg] with u hu he
  have ha : AnalyticOnNhd ℂ (baseFiber D u) (closedBall b r) :=
    fun _ ht => (hD.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [hp',hy,_h88642_mean_derivative hr ha]
  exact Filter.EventuallyEq.deriv_eq he
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TraceValue
section -- module Hilbert16.Flags.Displaced
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)
public def Displaced (F : Point n Y → ℂ) (g : Y → ℂ) :=
  L.TraceValue (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
public def DisplacedMap (F : Point n Y → E) (g : Y → E) :=
  L.TraceMap (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)
variable {L bg y} {F : Point n Y → ℂ} {g : Y → ℂ}
theorem Displaced.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.Displaced bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.Displaced bg y (u ∘ F) (u ∘ g) :=
  TraceValue.operation (F := F ∘ shiftPoint) (g := g ∘ shiftOrd) h
    (by simpa [shiftOrd] using ha)
lemma DisplacedMap.scalar (h : L.DisplacedMap bg y F g) : L.Displaced bg y F g := TraceMap.scalar h
lemma Displaced.toMap [LocallyCompactSpace Y] (h : L.Displaced bg y F g) : L.DisplacedMap bg y F g := TraceValue.toMap h
lemma DisplacedMap.pi [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.Displaced bg y (fun x => F x i) (fun x => g x i)) :
    L.DisplacedMap bg y F g := TraceMap.pi h
variable [IsScalarTower ℝ ℂ Y]
lemma Displaced.ordinary (hg : AnalyticAt ℂ g y) : L.Displaced bg y (g ∘ Prod.snd) g := by
  have ha : AnalyticAt ℂ (shiftOrd : Y × Point n Y → Y) (y,0) :=
    analyticAt_fst.add (analyticAt_snd.comp analyticAt_snd)
  exact TraceValue.ordinary (hg.comp_of_eq ha (add_zero y))
variable [CompleteSpace Y]
lemma Displaced.germ (h : L.Displaced bg y F g) : L.TraceValue bg y F g := by
  have ha : AnalyticAt ℂ (fun t : Y => (t,(0 : Point n Y))) y := analyticAt_id.prod analyticAt_const
  have hd := TraceValue.pull (r := fun t : Y => (t,(0 : Point n Y))) (x := y) h ha
  refine hd.congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x; exact congrArg F (add_zero x)
  intro u; exact congrArg g (add_zero u)
lemma DisplacedMap.germ {F : Point n Y → E} {g : Y → E} (h : L.DisplacedMap bg y F g) :
    L.TraceMap bg y F g := fun p => Displaced.germ (h p)
theorem Displaced.line [LocallyCompactSpace Y] (h : L.Displaced bg y F g) (v : Point n Y) :
    L.Displaced bg y (fun x => lineDeriv ℂ F x v) (fun t => lineDeriv ℂ g t v.2) := by
  let r := fun t : (Y × Point n Y) × ℂ => (t.1.1,t.1.2 + t.2 • v)
  have hr : AnalyticAt ℂ r ((y,0),0) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))
  have he : r ((y,0),0) = (y,0) := by simp [r]
  unfold Displaced at h
  rw [← he] at h
  have hp := h.pull hr
  change L.TraceValue (liftBG (liftBG bg (Point n Y)) ℂ) _ _ _ at hp
  refine hp.derivative.congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x
    unfold lineDeriv
    apply congrArg (fun k : ℂ → ℂ => deriv k 0)
    funext t
    exact congrArg F (add_assoc (below x) x.2.2 (t • v)).symm
  intro x
  unfold lineDeriv
  apply congrArg (fun k : ℂ → ℂ => deriv k 0)
  funext t
  exact congrArg g (add_assoc x.1 x.2.2 (t • v.2)).symm
omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem Displaced.analytic [LocallyCompactSpace Y] (h : L.Displaced bg y F g) :
    ∀ᶠ x in L.interiorFilter bg y, AnalyticAt ℂ F x := by
  obtain ⟨D,hd,he,_⟩ := h
  have ht := L.interiorFilter_append bg y (0 : Point n Y)
  filter_upwards [nested_eventual (ht.eventually hd.core.at_base.2.1),nested_eventual (ht.eventually he)] with x ha he
  have hu : AnalyticAt ℂ (fun v : Point n Y => (x.1,x.2,v)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hh : AnalyticAt ℂ (fun v => F (x+v)) 0 := (ha.self_of_nhds.comp_of_eq hu rfl).congr he
  have hv : AnalyticAt ℂ (fun w : Point n Y => w-x) x := analyticAt_id.sub analyticAt_const
  exact (hh.comp_of_eq hv (sub_self x)).congr (Eventually.of_forall fun z => congrArg F ((add_comm x (z-x)).trans (sub_add_cancel z x)))
omit [CompleteSpace Y] in
theorem Model.displaced [l.NeBot] {J : Set Y} (P : L.Model bg J) (hj : J ∈ 𝓝 y) : L.Displaced bg y P.value P.base := by
  obtain ⟨D,hD,hr,hc,hs⟩ := P.shift.side_family
  refine ⟨D,⟨_,shiftDomain_mem hj,hD.development hs,hD.clean⟩,?_,?_⟩
  · rw [hr]
    refine .of_forall fun x => ?_
    rw [Model.value,P.shift_action]
    rfl
  rw [hc]
  rfl
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Displaced
section -- module Hilbert16.Flags.TraceSolution
noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (bg : Fin (n+1) → Y → ℂ) (y : Y) (b : E)
lemma interiorFilter_below [CompleteSpace Y] :
    Tendsto below (L.interiorFilter (liftBG bg E) (y,b)) (L.interiorFilter bg y) :=
  L.interiorFilter_map bg (x := (y,b)) analyticAt_fst
lemma interiorFilter_arg : Tendsto (fun x => x.2.2) (L.interiorFilter (liftBG bg E) (y,b)) (𝓝 b) :=
  continuous_snd.continuousAt.tendsto.comp (L.interiorFilter_snd (liftBG bg E) (y,b))
lemma interiorFilter_insert [LocallyCompactSpace E] {v : Point n Y → E}
    (hv : Tendsto v (L.interiorFilter bg y) (𝓝 b)) :
    Tendsto (insertArg v) (L.interiorFilter bg y) (L.interiorFilter (liftBG bg E) (y,b)) :=
  (L.interiorFilter_append bg y b).comp (tendsto_id.prodMk hv)
variable [NormedSpace ℝ Y] [NormedSpace ℝ E]
public structure TraceSolution (F : Point n (Y × E) → E) (g : Y × E → E) where
  value : Point n Y → E
  center : Y → E
  limit : Tendsto value (L.interiorFilter bg y) (𝓝 b)
  base : center y = b
  analytic : AnalyticAt ℂ center y
  unique : ∀ᶠ x in L.interiorFilter (liftBG bg E) (y,b), F x = 0 ↔ value (below x) = x.2.2
  central : ∀ᶠ x in 𝓝 (y,b), g x = 0 ↔ center x.1 = x.2
  eval : ∀ {H h}, L.TraceValue (liftBG bg E) (y,b) H h →
    L.TraceValue bg y (H ∘ insertArg value) (h ∘ graphArg center)
variable {L bg y b} {F : Point n (Y × E) → E} {g : Y × E → E}
namespace TraceSolution
variable (s : L.TraceSolution bg y b F g)
lemma lift [LocallyCompactSpace E] :
    Tendsto (insertArg s.value) (L.interiorFilter bg y) (L.interiorFilter (liftBG bg E) (y,b)) :=
  L.interiorFilter_insert bg y b s.limit
lemma liftCenter : Tendsto (graphArg s.center) (𝓝 y) (𝓝 (y,b)) := by
  have ha := s.analytic.continuousAt.tendsto
  rw [s.base] at ha
  exact tendsto_id.prodMk_nhds ha
lemma solves [LocallyCompactSpace E] : ∀ᶠ x in L.interiorFilter bg y, F (insertArg s.value x) = 0 :=
  (s.lift.eventually s.unique).mono fun _ h => h.mpr rfl
lemma solves_center : ∀ᶠ x in 𝓝 y, g (graphArg s.center x) = 0 :=
  (s.liftCenter.eventually s.central).mono fun _ h => h.mpr rfl
lemma evalMap [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Point n (Y × E) → Z} {h : Y × E → Z}
    (hu : L.TraceMap (liftBG bg E) (y,b) H h) :
    L.TraceMap bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center) := fun p => s.eval (hu p)
lemma presented [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] : L.TraceMap bg y s.value s.center :=
  fun p => s.eval (TraceValue.ordinary ((p.analyticAt _).comp analyticAt_snd))
end TraceSolution
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ} {b : ℂ}
theorem TraceValue.solve (h : L.TraceValue (liftBG bg ℂ) (y,b) F g)
    (hz : g (y,b) = 0) (hd : deriv (fun z => g (y,z)) b ≠ 0) :
    Nonempty (L.TraceSolution bg y b F g) := by
  obtain ⟨D,hD,hf,hg⟩ := h
  have he : baseFiber D y =ᶠ[𝓝 b] (fun z => g (y,z)) :=
    hg.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [← he.deriv_eq] at hd
  obtain ⟨v⟩ := hD.core.solve (hg.self_of_nhds.trans hz) hd
  have hv := v.admitted.at_base.2.2
  rw [v.base] at hv
  refine ⟨⟨v.value,v.center,hv,v.base,v.admitted.at_base.1,?_,?_,?_⟩⟩
  · have hh := ((L.interiorFilter_below bg y b).prodMk (L.interiorFilter_arg bg y b)).eventually v.unique
    filter_upwards [hf,hh] with x hf hh
    rw [← hf]; exact hh
  · filter_upwards [hg,continuous_fst.continuousAt.tendsto.eventually v.central,
      continuous_snd.continuousAt.tendsto.eventually (ball_mem_nhds b v.pos)] with x hg hv ht
    rw [← hg]
    change baseFiber D x.1 x.2 = 0 ↔ v.center x.1 = x.2
    exact ⟨fun hz => (hv.unique _ (ball_subset_closedBall ht) hz).symm,fun he => by rw [← he]; exact hv.zero⟩
  intro H u hu
  obtain ⟨E,hE,hh,hc⟩ := hu
  obtain ⟨G,hG,hr,ht⟩ := v.evaluate hD hE
  have hb := v.admitted.at_base.1.continuousAt.tendsto
  rw [v.base] at hb
  exact ⟨G,hG,hr.trans (hh.comp_tendsto (L.interiorFilter_insert bg y b hv)),
    ht.trans (hc.comp_tendsto (tendsto_id.prodMk_nhds hb))⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TraceSolution
section -- module Hilbert16.Flags.TraceBlocks
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n)
public def TraceSolvable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
    {F : Point n (Y × E) → E} {g : Y × E → E},
    L.TraceMap (liftBG bg E) (y,b) F g → g (y,b) = 0 →
      HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) b → Nonempty (L.TraceSolution bg y b F g)
lemma traceSolvable_scalar : L.TraceSolvable ℂ := by
  intro Y _ _ _ _ _ _ bg y b F g h hz hd
  exact h.scalar.solve hz (by rw [hd.hasDerivAt.deriv]; exact one_ne_zero)
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E]
lemma traceSolvable_subsingleton [Subsingleton E] : L.TraceSolvable E := by
  intro Y _ _ _ _ _ _ bg y b F g _ _ _
  refine ⟨⟨fun _ => b,fun _ => b,tendsto_const_nhds,rfl,analyticAt_const,?_,?_,?_⟩⟩
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  intro H h hu
  exact hu.pull (r := fun u : Y => (u,b)) (analyticAt_id.prod analyticAt_const)
variable {L} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] [LocallyCompactSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
  {F : Point n (Y × E) → E} {g : Y × E → E}
theorem TraceSolvable.transform (h : L.TraceSolvable Z) (P : Z ≃L[ℂ] E) (Q : E ≃L[ℂ] Z)
    (hf : L.TraceMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : HasFDerivAt (fun t => Q (g (y,P t))) (ContinuousLinearMap.id ℂ Z) (P.symm b)) :
    Nonempty (L.TraceSolution bg y b F g) := by
  let r := fun x : Y × Z => (x.1,P x.2)
  let t := fun x : Y × E => (x.1,P.symm x.2)
  have hr : AnalyticAt ℂ r (y,P.symm b) := analyticAt_fst.prod ((P.analyticAt _).comp analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,b) := analyticAt_fst.prod ((P.symm.analyticAt _).comp analyticAt_snd)
  have he : r (y,P.symm b) = (y,b) := by simp [r]
  let G := Q ∘ F ∘ Prod.map id r
  let u := Q ∘ g ∘ r
  have hg : L.TraceMap (liftBG bg Z) (y,P.symm b) G u := by
    rw [← he] at hf
    exact (hf.pull hr).map Q.toContinuousLinearMap
  have hu : u (y,P.symm b) = 0 := by simp [u,he,hz]
  obtain ⟨v⟩ := h hg hu hd
  refine ⟨⟨P ∘ v.value,P ∘ v.center,?_,?_,(P.analyticAt _).comp v.analytic,?_,?_,?_⟩⟩
  · simpa using P.continuous.continuousAt.tendsto.comp v.limit
  · simp [v.base]
  · have hh := (L.interiorFilter_map (liftBG bg Z) ht).eventually v.unique
    filter_upwards [hh] with x hx
    change Q (F (x.1,x.2.1,P (P.symm x.2.2))) = 0 ↔ v.value (below x) = P.symm x.2.2 at hx
    rw [P.apply_symm_apply,Q.map_eq_zero_iff] at hx
    exact hx.trans P.eq_symm_apply
  · filter_upwards [ht.continuousAt.tendsto.eventually v.central] with x hx
    change Q (g (x.1,P (P.symm x.2))) = 0 ↔ v.center x.1 = P.symm x.2 at hx
    rw [P.apply_symm_apply,Q.map_eq_zero_iff] at hx
    exact hx.trans P.eq_symm_apply
  intro H k hu
  rw [← he] at hu
  exact v.eval (hu.pull hr)
theorem TraceSolvable.equiv (h : L.TraceSolvable Z) (P : Z ≃L[ℂ] E) : L.TraceSolvable E := by
  intro Y _ _ _ _ _ _ bg y b F g hf hz hd
  apply h.transform P P.symm hf hz
  have hv : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) (P (P.symm b)) := by rwa [P.apply_symm_apply]
  have hu := P.symm.hasFDerivAt.comp (P.symm b) (hv.comp _ P.hasFDerivAt)
  have he : P.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℂ E ∘L P.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ Z := by ext; simp
  rw [he] at hu
  exact hu
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] in
private lemma _h38300_block_iff {f : E × Z → E × Z} {k : E → Z} {s t : E} {z : Z}
    (h : (f (t,k t)).1 = 0 ↔ s = t) (g : (f (t,z)).2 = 0 ↔ k t = z) :
    f (t,z) = 0 ↔ (s,k s) = (t,z) := by
  constructor
  · intro he
    have hz := g.mp (congrArg Prod.snd he)
    have ht : s = t := by apply h.mp; rw [hz,he]; rfl
    rw [ht,hz]
  intro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact Prod.ext (h.mpr rfl) (g.mpr rfl)
set_option maxHeartbeats 1250000 in
theorem TraceSolvable.blocks [LocallyCompactSpace E] (he : L.TraceSolvable E) (hz : L.TraceSolvable Z) :
    L.TraceSolvable (E × Z) := by
  rintro Y _ _ _ _ _ _ bg y ⟨a,b⟩ F g hf h0 hd
  let r := fun w : (Y × E) × Z => (w.1.1,w.1.2,w.2)
  let t := fun w : Y × (E × Z) => ((w.1,w.2.1),w.2.2)
  have hr : AnalyticAt ℂ r ((y,a),b) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,a,b) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  let G := F ∘ Prod.map id r
  let k := g ∘ r
  let c := liftBG bg E
  have hc : L.TraceMap (liftBG c Z) ((y,a),b) G k := hf.pull (r := r) (x := ((y,a),b)) hr
  let P := ContinuousLinearMap.fst ℂ E Z
  let Q := ContinuousLinearMap.snd ℂ E Z
  have hh : HasFDerivAt (fun w => Q (k ((y,a),w))) (ContinuousLinearMap.id ℂ Z) b := by
    have h := Q.hasFDerivAt.comp b (hd.comp b (hasFDerivAt_prodMk_right a b))
    have he : Q ∘L (ContinuousLinearMap.id ℂ (E × Z) ∘L ContinuousLinearMap.inr ℂ E Z) =
        ContinuousLinearMap.id ℂ Z := rfl
    rw [he] at h
    exact h
  obtain ⟨v⟩ := hz (hc.map Q) (congrArg Prod.snd h0) hh
  let H := P ∘ G ∘ insertArg v.value
  let h := P ∘ k ∘ graphArg v.center
  have hH : L.TraceMap c (y,a) H h := v.evalMap (hc.map P)
  have h₀ : h (y,a) = 0 := by
    change (g (y,a,v.center (y,a))).1 = 0
    rw [v.base,h0]; rfl
  have h₁ : HasFDerivAt (fun u => h (y,u)) (ContinuousLinearMap.id ℂ E) a := by
    let z := fun u => v.center (y,u)
    have ha : AnalyticAt ℂ z a := v.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hv := (hasFDerivAt_id (𝕜 := ℂ) a).prodMk ha.differentiableAt.hasFDerivAt
    have hd' : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ (E × Z)) (a,z a) := by
      rwa [show z a = b from v.base]
    have hj := P.hasFDerivAt.comp a (HasFDerivAt.comp (f := fun u => (u,z u)) a hd' hv)
    have he : P ∘L (ContinuousLinearMap.id ℂ (E × Z) ∘L ((ContinuousLinearMap.id ℂ E).prod (fderiv ℂ z a))) =
        ContinuousLinearMap.id ℂ E := rfl
    rw [he] at hj
    exact hj
  obtain ⟨u⟩ := he hH h₀ h₁
  let sol := fun w => (u.value w,v.value (insertArg u.value w))
  let base := fun w => (u.center w,v.center (graphArg u.center w))
  have hw : graphArg u.center y = (y,a) := by simp [graphArg,u.base]
  have hg : AnalyticAt ℂ (graphArg u.center) y := analyticAt_id.prod u.analytic
  refine ⟨⟨sol,base,u.limit.prodMk_nhds (v.limit.comp u.lift),?_,
    u.analytic.prod (v.analytic.comp_of_eq hg hw),?_,?_,?_⟩⟩
  · simp [base,hw,u.base,v.base]
  · have ha := L.interiorFilter_map (liftBG c Z) ht
    have hb := (L.interiorFilter_below c (y,a) b).comp ha
    filter_upwards [ha.eventually v.unique,hb.eventually u.unique] with w hv hu
    exact _h38300_block_iff (f := fun p => F (w.1,w.2.1,p)) (k := fun t => v.value (w.1,w.2.1,t))
      (s := u.value (below w)) (t := w.2.2.1) (z := w.2.2.2) hu hv
  · have ha := ht.continuousAt.tendsto
    have hb := continuous_fst.continuousAt.tendsto.comp ha
    filter_upwards [ha.eventually v.central,hb.eventually u.central] with w hv hu
    exact _h38300_block_iff (f := fun p => g (w.1,p)) (k := fun t => v.center (w.1,t))
      (s := u.center w.1) (t := w.2.1) (z := w.2.2) hu hv
  intro F f hf
  exact u.eval (v.eval (hf.pull (r := r) (x := ((y,a),b)) hr))
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
lemma traceSolvable_fin (d : ℕ) : L.TraceSolvable (Fin d → ℂ) := by
  induction d with
  | zero => exact L.traceSolvable_subsingleton
  | succ d ih =>
    let P : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d+1) → ℂ) := (LinearEquiv.ofFinrankEq ((Fin d → ℂ) × ℂ) (Fin (d+1) → ℂ)
      (show Module.finrank ℂ _ = _ by simp [Module.finrank_prod])).toContinuousLinearEquiv
    have H : L.TraceSolvable ((Fin d → ℂ) × ℂ) := ih.blocks L.traceSolvable_scalar
    intro Y _ _ _ _ _ _ bg y b F g hf hz hd
    exact H.equiv P hf hz hd
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
lemma traceSolvable_finite [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : L.TraceSolvable E := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  intro Y _ _ _ _ _ _ bg y b F g hf hz hd
  exact TraceSolvable.equiv (L.traceSolvable_fin (Module.finrank ℂ E)) (coordinates (E := E)).symm hf hz hd
variable {L} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → E} {g : Y → E}
  (h : L.TraceMap bg y F g)
include h
theorem TraceMap.analytic : AnalyticAt ℂ g y := by
  let P := coordinates (E := E)
  have ha : AnalyticAt ℂ (P ∘ g) y := AnalyticAt.pi fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).analytic
  have he : P.symm ∘ P ∘ g = g := funext fun _ => P.symm_apply_apply _
  rw [← he]
  exact (P.symm.analyticAt _).comp ha
theorem TraceMap.limit : Tendsto F (L.interiorFilter bg y) (𝓝 (g y)) := by
  let P := coordinates (E := E)
  have ha : Tendsto (P ∘ F) (L.interiorFilter bg y) (𝓝 (P (g y))) := tendsto_pi_nhds.mpr fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).limit
  have he : P.symm ∘ P ∘ F = F := funext fun _ => P.symm_apply_apply _
  simpa only [he,ContinuousLinearEquiv.symm_apply_apply] using P.symm.continuous.continuousAt.tendsto.comp ha
omit h
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {b : E} {F : Point n (Y × E) → E} {g : Y × E → E}
theorem TraceMap.solve (hf : L.TraceMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) : Nonempty (L.TraceSolution bg y b F g) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨D,hD⟩ := hd
  let P := ContinuousLinearEquiv.refl ℂ E
  apply TraceSolvable.transform (L.traceSolvable_finite (E := E)) P D.symm hf hz
  have ha : AnalyticAt ℂ (fun t => g (y,t)) b := hf.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hu := D.symm.hasFDerivAt.comp b ha.differentiableAt.hasFDerivAt
  have he : D.symm.toContinuousLinearMap ∘L D.toContinuousLinearMap = ContinuousLinearMap.id ℂ E := by ext; simp
  rw [← hD,he] at hu
  exact hu
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.TraceBlocks
section -- module Hilbert16.Flags.DisplacedSolve
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma Displaced.input {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ}
    (h : L.Displaced (liftBG bg E) (y,b) F g) :
    L.TraceValue (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have ha : AnalyticAt ℂ (fillInput (n := n)) ((y,0),b) :=
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
      ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
        ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_const))
  have he : fillInput (n := n) ((y,0),b) = ((y,b),0) := rfl
  unfold Displaced at h
  rw [← he] at h
  refine (h.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x
    change F (_,_,x.2.2 + 0) = F (_,_,x.2.2)
    rw [add_zero]; rfl
  intro t
  change g (_,t.2 + 0) = g (_,t.2)
  rw [add_zero]; rfl
lemma DisplacedMap.input [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : Point n (Y × E) → Z} {g : Y × E → Z}
    (h : L.DisplacedMap (liftBG bg E) (y,b) F g) :
    L.TraceMap (liftBG (liftBG bg (Point n Y)) E) ((y,0),b) (F ∘ inputPoint) (g ∘ inputOrd) :=
  fun p => Displaced.input (F := p ∘ F) (g := p ∘ g) (h p)
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}
  {F : Point n (Y × E) → E} {g : Y × E → E}
public def TraceSolution.Strong (s : L.TraceSolution bg y b F g) :=
  ∀ {H h}, L.Displaced (liftBG bg E) (y,b) H h →
    L.Displaced bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center)
variable [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E]
lemma TraceSolution.Strong.presented {s : L.TraceSolution bg y b F g} (hs : s.Strong) :
    L.DisplacedMap bg y s.value s.center :=
  fun p => hs (Displaced.ordinary ((p.analyticAt _).comp analyticAt_snd))
variable [CompleteSpace Y] [FiniteDimensional ℂ E]
omit [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
public def TraceSolution.replace (s : L.TraceSolution bg y b F g) (u : Point n Y → E) (he : s.value =ᶠ[L.interiorFilter bg y] u) :
    L.TraceSolution bg y b F g where
  value := u
  center := s.center
  limit := s.limit.congr' he
  base := s.base
  analytic := s.analytic
  unique := by
    filter_upwards [s.unique,(L.interiorFilter_below bg y b).eventually he] with x hx hu
    rw [← hu]; exact hx
  central := s.central
  eval {H h} hh := (s.eval hh).congr (he.mono fun x hx => congrArg (fun v => H (append (x,v))) hx) .rfl
omit [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ Y] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
lemma unshift_interior {P : Point n Y → Prop}
    (h : ∀ᶠ x in L.interiorFilter (liftBG bg (Point n Y)) (y,0), P (shiftPoint x)) :
    ∀ᶠ x in L.interiorFilter bg y, P x := by
  have ha : AnalyticAt ℂ (fun t : Y => (t,(0 : Point n Y))) y := analyticAt_id.prod analyticAt_const
  filter_upwards [(L.interiorFilter_map (liftBG bg (Point n Y)) ha).eventually h] with w hw
  change P (w+0) at hw
  rwa [add_zero] at hw
theorem DisplacedMap.solve_shifted [LocallyCompactSpace Y] (hf : L.DisplacedMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.TraceSolution bg y b F g, s.Strong ∧
      ∀ᶠ x in L.interiorFilter (liftBG bg (Point n Y)) (y,0), F (insertArg s.value (shiftPoint x)) = 0 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨v⟩ := hf.germ.solve hz hd
  obtain ⟨w⟩ := hf.input.solve (by simpa only [comp_apply,inputOrd_at] using hz)
    (by simpa only [comp_apply,inputOrd_at] using hd)
  let k := L.interiorFilter (liftBG bg (Point n Y)) (y,0)
  have hu : ∀ᶠ p in k ×ˢ 𝓝 b, F (append (shiftPoint p.1,p.2)) = 0 ↔ w.value p.1 = p.2 :=
    (L.interiorFilter_append _ _ b).eventually w.unique
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hu
  let u (x : Point n Y) := Classical.epsilon (fun t => t ∈ V ∧ F (append (x,t)) = 0)
  have he : w.value =ᶠ[k] u ∘ shiftPoint := by
    filter_upwards [hU,w.limit.eventually hV,w.solves] with x hx hm hs
    have hb : u (shiftPoint x) ∈ V ∧ F (append (shiftPoint x,u (shiftPoint x))) = 0 :=
      (Classical.epsilon_spec (show ∃ t ∈ V, F (append (shiftPoint x,t)) = 0 from ⟨w.value x,hm,hs⟩))
    exact (h (a := (x,u (shiftPoint x))) ⟨hx,hb.1⟩).mp hb.2
  have hq : ∀ᶠ x in L.interiorFilter bg y, ∀ t ∈ V, F (append (x,t)) = 0 ↔ u x = t := by
    apply unshift_interior
    filter_upwards [hU,he] with x hx he t ht
    rw [← show w.value x = u (shiftPoint x) from he]
    exact h (a := (x,t)) ⟨hx,ht⟩
  have hv : v.value =ᶠ[L.interiorFilter bg y] u := by
    filter_upwards [hq,v.limit.eventually hV,v.solves] with x hx hm hs
    exact ((hx _ hm).mp hs).symm
  have hc : w.center =ᶠ[𝓝 (y,0)] v.center ∘ shiftOrd := by
    have ht := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
    simp only [shiftOrd,Prod.snd_zero,add_zero] at ht
    have hh := w.analytic.continuousAt.tendsto
    rw [w.base] at hh
    filter_upwards [(ht.prodMk_nhds hh).eventually v.central,w.solves_center] with x hx hs
    exact (hx.mp hs).symm
  have hs : ∀ᶠ x in k, F (insertArg u (shiftPoint x)) = 0 := by
    filter_upwards [he,w.solves] with x hx hs
    change F (append (shiftPoint x,u (shiftPoint x))) = 0
    rw [← show w.value x = u (shiftPoint x) from hx]
    exact hs
  refine ⟨v.replace u hv,fun {H h} hh => ?_,hs⟩
  refine (w.eval hh.input).congr ?_ ?_
  · exact he.mono fun x hx => congrArg (fun t => H (append (shiftPoint x,t))) hx
  exact hc.mono fun x hx => congrArg (fun t => h (shiftOrd x,t)) hx
theorem DisplacedMap.solve [LocallyCompactSpace Y] (hf : L.DisplacedMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.TraceSolution bg y b F g, s.Strong := by
  obtain ⟨s,hs,_⟩ := hf.solve_shifted hz hd
  exact ⟨s,hs⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DisplacedSolve
section -- module Hilbert16.Flags.StrongRebase
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {x : X} {y : Y}
  {v : X → Fin (n+1) → ℂ} {k r : X → Y}
public def place (v : X → Fin (n+1) → ℂ) (r : X → Y) (w : Point n X) : Point n Y := (w.1 + v w.2,r w.2)
theorem StrongValue.place {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.StrongValue bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (hv : AnalyticAt ℂ v x)
    (h₁ : k x = y) (h₂ : r x = y) (h₃ : v x = 0) :
    L.StrongValue (fun i => bg i ∘ k) x (F ∘ place v r) (g ∘ r) := by
  let u := fun t : X × Point n X => (k t.1,t.2.1 + v (shiftOrd t),r (shiftOrd t)-k t.1)
  have he : u (x,0) = (y,0) := by simp [u,shiftOrd,h₁,h₂,h₃]
  have ha : AnalyticAt ℂ u (x,0) := by
    have hs := analytic_shiftOrd (x,(0 : Point n X))
    have hb : AnalyticAt ℂ (fun t : X × Point n X => k t.1) (x,0) := hk.comp_of_eq analyticAt_fst rfl
    exact hb.prod (((analyticAt_fst.comp analyticAt_snd).add (hv.comp_of_eq hs (add_zero _))).prod
      ((hr.comp_of_eq hs (add_zero _)).sub hb))
  unfold StrongValue at hf
  rw [← he] at hf
  refine (hf.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro w
    change F (w.1 + (w.2.2.1 + v (shiftOrd w.2)), k w.2.1 + (r (shiftOrd w.2)-k w.2.1)) =
      F ((w.1+w.2.2.1) + v (shiftOrd w.2),r (shiftOrd w.2))
    rw [add_assoc,add_sub_cancel]
  intro t
  change g (k t.1 + (r (shiftOrd t)-k t.1)) = g (r (shiftOrd t))
  rw [add_sub_cancel]
theorem StrongValue.rebase {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.StrongValue bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.StrongValue (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) := by
  have hu := hf.place (v := fun _ => 0) hk hr analyticAt_const h₁ h₂ rfl
  have he : Layout.place (n := n) (fun _ => 0) r = Prod.map id r := by funext w; simp [Layout.place,Prod.map]
  rwa [he] at hu
theorem StrongMap.rebase [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point n Y → E} {g : Y → E}
    (hf : L.StrongMap bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.StrongMap (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) :=
  fun p => StrongValue.rebase (F := p ∘ F) (g := p ∘ g) (hf p) hk hr h₁ h₂
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StrongRebase
section -- module Hilbert16.Flags.DisplacedAssign
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {y : Y} {e : Exponent (n+1)}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma Displaced.power [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (he : 0 < e) :
    L.Displaced bg y (powerFn e) 0 := by
  let a : Y × Point n Y → ℂ := powerFn e ∘ Prod.snd
  let D : Tree n (Y × Point n Y) (n+1) := Tree.atom le_rfl e a
  have hd : L.Resolved (liftBG bg (Point n Y)) univ D :=
    Resolved.atom he.le (fun _ _ => (analytic_powerFn _ _).comp analyticAt_snd)
  refine ⟨D,⟨univ,univ_mem,hd⟩,Eventually.of_forall ?_,?_⟩
  · intro x
    rw [show D = _ from rfl,Tree.atom_root,Tree.atomFn,comp_apply,shift_powerFn]
    rfl
  simp [D,Tree.center_atom,he.ne]
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {x : X} {y : Y}
  {v : X → Fin (n+1) → ℂ} {k r : X → Y}
theorem Displaced.place {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.Displaced bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (hv : AnalyticAt ℂ v x)
    (h₁ : k x = y) (h₂ : r x = y) (h₃ : v x = 0) :
    L.Displaced (fun i => bg i ∘ k) x (F ∘ place v r) (g ∘ r) := by
  let u := fun t : X × Point n X => (k t.1,t.2.1 + v (shiftOrd t),r (shiftOrd t)-k t.1)
  have he : u (x,0) = (y,0) := by simp [u,shiftOrd,h₁,h₂,h₃]
  have ha : AnalyticAt ℂ u (x,0) := by
    have hs := analytic_shiftOrd (x,(0 : Point n X))
    have hb : AnalyticAt ℂ (fun t : X × Point n X => k t.1) (x,0) := hk.comp_of_eq analyticAt_fst rfl
    exact hb.prod (((analyticAt_fst.comp analyticAt_snd).add (hv.comp_of_eq hs (add_zero _))).prod
      ((hr.comp_of_eq hs (add_zero _)).sub hb))
  unfold Displaced at hf
  rw [← he] at hf
  refine (hf.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro w
    change F (w.1 + (w.2.2.1 + v (shiftOrd w.2)), k w.2.1 + (r (shiftOrd w.2)-k w.2.1)) =
      F ((w.1+w.2.2.1) + v (shiftOrd w.2),r (shiftOrd w.2))
    rw [add_assoc,add_sub_cancel]
  intro t
  change g (k t.1 + (r (shiftOrd t)-k t.1)) = g (r (shiftOrd t))
  rw [add_sub_cancel]
theorem Displaced.rebase {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.Displaced bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.Displaced (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) := by
  have hu := hf.place (v := fun _ => 0) hk hr analyticAt_const h₁ h₂ rfl
  have he : Layout.place (n := n) (fun _ => 0) r = Prod.map id r := by funext w; simp [Layout.place,Prod.map]
  rwa [he] at hu
theorem DisplacedMap.rebase [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point n Y → E} {g : Y → E}
    (hf : L.DisplacedMap bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.DisplacedMap (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) :=
  fun p => Displaced.rebase (F := p ∘ F) (g := p ∘ g) (hf p) hk hr h₁ h₂
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}
lemma Displaced.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.Displaced bg y F g) (hg : L.Displaced bg y G u) :
    L.Displaced bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.Displaced bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact Displaced.operation ht (P.analyticAt _)
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}
lemma DisplacedMap.sub (hf : L.DisplacedMap bg y U u) (hg : L.DisplacedMap bg y V v) :
    L.DisplacedMap bg y (U-V) (u-v) := by
  intro p
  have h := Displaced.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact TraceValue.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)
lemma Displaced.add {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.Displaced bg y F g) (hg : L.Displaced bg y G u) :
    L.Displaced bg y (F+G) (g+u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.Displaced bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) + ContinuousLinearMap.proj true
  exact Displaced.operation ht (P.analyticAt _)
lemma DisplacedMap.add (hf : L.DisplacedMap bg y U u) (hg : L.DisplacedMap bg y V v) :
    L.DisplacedMap bg y (U+V) (u+v) := by
  intro p
  have h := Displaced.add (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact TraceValue.congr h (Eventually.of_forall fun _ => (map_add p _ _).symm)
    (Eventually.of_forall fun _ => (map_add p _ _).symm)
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}
theorem DisplacedMap.assign (hf : L.DisplacedMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.Displaced (liftBG bg E) (y,b) F g) :
    L.Displaced bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.DisplacedMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => Displaced.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.DisplacedMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.rebase (x := (y,b)) analyticAt_fst analyticAt_fst rfl rfl)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s,hs,he⟩ := hh.solve_shifted (by simp [h,hb]) hd
  have hc := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
  simp only [shiftOrd,Prod.snd_zero,add_zero] at hc
  refine TraceValue.congr (hs hg) ?_ ?_
  · filter_upwards [he] with x hx
    exact congrArg (fun z => F (append (shiftPoint x,z))) (sub_eq_zero.mp hx)
  filter_upwards [hc.eventually s.solves_center] with x hx
  exact congrArg (fun z => g (shiftOrd x,z)) (sub_eq_zero.mp hx)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DisplacedAssign
section -- module Hilbert16.Insertion.Forms
noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} (D : System α)
theorem scale_form (j : Fin (D.n+1)) : D.node j ∈ D.W.forms := by
  have h := D.W.scale_mem j.rev
  change D.node j.rev.rev ∈ _ at h
  simpa only [Fin.rev_rev] using h
theorem forms {z : α → ℝ} (hz : z ∈ Submodule.span ℝ (↑D.f.nodes : Set (α → ℝ))) :
    ∃ u, Represents D.f z u ∧ u ∈ D.W.forms := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨j,hj⟩ := D.M.index.surjective ⟨z,h⟩
      have he : D.M.scale j = z := congrArg Subtype.val hj
      exact ⟨D.node j,he ▸ D.spec j,D.scale_form j⟩
    let i : ↥D.f.ordinary := ⟨z,h⟩
    let u := ordinary D.f i
    exact ⟨u,⟨u.analyticAt,fun _ _ => rfl⟩,0,ContinuousLinearMap.proj i,0,fun q => by simp [u,ordinary]⟩
  | zero => exact ⟨0,⟨fun _ => analyticAt_const,fun _ _ => rfl⟩,D.W.forms.zero_mem⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨u,⟨hu,he⟩,hm⟩ := hx
    obtain ⟨v,⟨hv,hh⟩,hn⟩ := hy
    exact ⟨u+v,⟨fun _ => (hu _).add (hv _),fun a h => congrArg₂ (·+·) (he a h) (hh a h)⟩,
      D.W.forms.add_mem hm hn⟩
  | smul r _ _ hx =>
    obtain ⟨u,⟨hu,he⟩,hm⟩ := hx
    exact ⟨r • u,⟨fun _ => (hu _).const_smul,fun a h => congrArg (r • ·) (he a h)⟩,
      D.W.forms.smul_mem r hm⟩
theorem form {z : α → ℝ} {u : Space D.f → ℝ} (h : Represents D.f z u)
    (hz : z ∈ Submodule.span ℝ (↑D.f.nodes : Set (α → ℝ))) : u ∈ D.W.forms := by
  obtain ⟨v,hv,hm⟩ := D.forms hz
  rwa [D.full.unique h.1 hv.1 (fun a ha => (h.2 _ ha).trans (hv.2 _ ha).symm)]
theorem exponential {u : Space D.f → ℝ} (hm : u ∈ D.W.forms) : D.chart.Monomial (Real.exp ∘ u) := by
  obtain ⟨a,L,b,h⟩ := hm
  have ht : Tendsto (fun q : ℕ × D.box.Y => Real.exp (L q.2 + b)) D.box.slices
      (𝓝 (Real.exp (L D.box.b + b))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (((L.continuous.tendsto _).comp tendsto_snd).add_const b)
  refine ⟨a,_,(Real.exp_pos _).ne',ht.congr' (Eventually.of_forall fun q => ?_)⟩
  change Real.exp (L q.2 + b) = Real.exp (u (D.box.slice q)) / Real.exp (-D.W.charge a (D.box.slice q))
  rw [h,Real.exp_add (-D.W.charge a _),mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rfl
end Hilbert16.Insertion.System
end
end -- module Hilbert16.Insertion.Forms
section -- module Hilbert16.Insertion.Extension
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type}
public structure Extension (D : System α) (w : ℕ → ℝ) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  E : System (α × ℝ)
  add : Addition D.f E.f
  sequence : ∀ i, E.x i = (D.x (σ i),w (σ i))
theorem extension (D : System α) (w : ℕ → ℝ) : Nonempty (Extension D w) := by
  obtain ⟨σ,g,k,hs,h,⟨M⟩⟩ := extend D.M w
  have ht : Tendsto Prod.fst (map (fun i => (D.x (σ i),w (σ i))) atTop) (map D.x atTop) :=
    tendsto_map'_iff.mpr (tendsto_map.comp hs.tendsto_atTop)
  have hu := (Addition.regular h D.M.valid M.valid ht D.full).2.1
  exact ⟨σ,hs,⟨g,_,k,M,hu⟩,h,fun _ => rfl⟩
namespace Extension
variable {D : System α} {w : ℕ → ℝ} (T : Extension D w)
public abbrev old := T.add.old
public abbrev logWidth := T.add.logWidth T.E.M.valid
public abbrev back := T.add.back T.E.M.valid
public def width := Real.exp ∘ (-T.logWidth)
theorem projects : Tendsto Prod.fst (map T.E.x atTop) (map D.x atTop) := by
  rw [tendsto_map'_iff]
  refine (tendsto_map.comp T.inc.tendsto_atTop).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg Prod.fst (T.sequence i).symm
theorem regular : ∀ᶠ i in atTop, Bijective (fderiv ℝ T.back (T.E.box.atHit i)) :=
  (T.add.regular D.M.valid T.E.M.valid T.projects D.full).2.2
theorem count : T.E.box.dim ≤ D.box.dim + 1 := T.add.ordinary_count D.M.valid T.E.M.valid T.projects D.full
theorem hit (i) : T.old (T.E.box.atHit i) = D.box.atHit (T.σ i) := by
  change T.add.old (read T.E.f (T.E.x i)) = read D.f (D.x (T.σ i))
  rw [T.add.project,T.sequence]
theorem base : T.add.second T.E.box.b = D.box.b := by
  have hu := (T.add.second.continuous.tendsto _).comp T.E.box.hy
  have ht : Tendsto (D.box.y ∘ T.σ) atTop (𝓝 (T.add.second T.E.box.b)) :=
    hu.congr' (Eventually.of_forall fun i => congrArg Prod.snd (T.hit i))
  exact tendsto_nhds_unique ht (D.box.hy.comp T.inc.tendsto_atTop)
theorem at_log : ∀ᶠ i in atTop, T.logWidth (T.E.box.atHit i) = w (T.σ i) := by
  filter_upwards [tendsto_map.eventually (late T.E.M.valid)] with i hi
  exact ((T.add.log_spec T.E.M.valid).2 _ hi).trans (congrArg Prod.snd (T.sequence i))
theorem log_form : T.logWidth ∈ T.E.W.forms :=
  T.E.form (T.add.log_spec T.E.M.valid) T.add.equation
theorem mono : T.E.chart.Monomial T.width := T.E.exponential (T.E.W.forms.neg_mem T.log_form)
public def index (i : Fin (D.n+1)) : Fin (T.E.n+1) :=
  T.E.M.index.symm ⟨lift (D.M.scale i),T.add.scales (Finset.mem_map.mpr ⟨_,(D.M.index i).2,rfl⟩)⟩
theorem exact_node (i : Fin (D.n+1)) : D.node i ∘ T.old = T.E.node (T.index i) := by
  have hd := D.spec i
  have he := T.E.spec (T.index i)
  refine T.E.full.unique (fun z => (hd.1 _).comp (T.old.analyticAt z)) he.1 (fun a ha => ?_)
  have hb := hd.2 a.1 (T.add.active_fst ha)
  have hc := he.2 a ha
  simp only [Layout.scale,index,Equiv.apply_symm_apply] at hc
  exact hb.trans hc.symm
theorem old_monomial (a : Exponent (D.n+1)) : T.E.chart.Monomial (D.W.monomial a ∘ T.old) := by
  have hs : (D.W.charge a ∘ T.old) ∈ T.E.W.forms := by
    have he : D.W.charge a ∘ T.old = ∑ i, ofLex a i • T.E.node (T.index i.rev) := by
      funext z
      simp only [comp_apply,Scales.charge,Finset.sum_apply,Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (ofLex a i • ·) (congrFun (T.exact_node i.rev) z)
    rw [he]
    exact T.E.W.forms.sum_mem fun i _ => T.E.W.forms.smul_mem _ (T.E.scale_form _)
  exact T.E.exponential (T.E.W.forms.neg_mem hs)
end Extension
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Extension
section -- module Hilbert16.Insertion.Total
noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type}
public def System.Total (D : System α) := ∀ p, ∃ a ∈ active D.f, read D.f a = p
theorem System.total_start {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Elimination.Flagged a) :
    (start C).Total := fun p => ⟨C.back p,C.back_mem p,C.coords_back p⟩
theorem System.equal (D : System α) {z : α → ℝ} {u v} (h : Represents D.f z u)
    (hv : Represents D.f z v) : u = v :=
  D.full.unique h.1 hv.1 (fun a ha => (h.2 a ha).trans (hv.2 a ha).symm)
theorem System.positive (D : System α) {z : α → ℝ} {u} (h : Represents D.f z u) (hz : z ∈ D.f.dependent)
    (p : Space D.f) : 0 < u p := by
  obtain ⟨j,hj⟩ := D.M.index.surjective ⟨z,D.M.valid.dep hz⟩
  have he : D.M.scale j = z := congrArg Subtype.val hj
  have hd : D.M.dep j := by change D.M.scale j ∈ _; rwa [he]
  rw [D.equal h (he ▸ D.spec j),D.dependent hd]
  exact Real.exp_pos _
namespace Extension
variable {D : System α} {w : ℕ → ℝ} (T : Extension D w) (p : Space T.E.f) (b : α × ℝ)
private def consistent : Submodule ℝ (α × ℝ → ℝ) where
  carrier := {z | ∃ u, Represents T.E.f z u ∧ u p = z b}
  zero_mem' := ⟨0,⟨fun _ => analyticAt_const,fun _ _ => rfl⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,⟨hu,he⟩,ha⟩ ⟨v,⟨hv,hg⟩,hb⟩
    exact ⟨u+v,⟨fun z => (hu _).add (hv _),fun a h => congrArg₂ (·+·) (he a h) (hg a h)⟩,
      congrArg₂ (·+·) ha hb⟩
  smul_mem' := by
    rintro t _ ⟨u,⟨hu,he⟩,ha⟩
    exact ⟨t • u,⟨fun z => (hu z).const_smul,fun a h => congrArg (t • ·) (he a h)⟩,congrArg (t • ·) ha⟩
theorem recover_all (hb : b.1 ∈ active D.f) (he : before D.f b = T.back p) :
    b ∈ active T.E.f ∧ read T.E.f b = p := by
  have h₁ : read D.f b.1 = T.old p := congrArg Prod.fst he
  have h₂ : b.2 = T.logWidth p := congrArg Prod.snd he
  have hh : ∀ z ∈ T.E.f.nodes, z ∈ T.consistent p b := by
    refine T.add.forward _ ?_ ⟨T.logWidth,T.add.log_spec T.E.M.valid,h₂.symm⟩ ?_
    · intro z hz
      rw [nodes] at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨u,hu,hv⟩ := representatives D.M.valid (Submodule.subset_span hx)
      exact ⟨u ∘ T.old,⟨fun y => (hu _).comp (T.old.analyticAt y),fun a ha => hv _ (T.add.active_fst ha)⟩,
        (congrArg u h₁.symm).trans (hv _ hb)⟩
    rintro z hz ⟨u,hu,he⟩
    exact ⟨Real.log ∘ u,⟨fun q => (analyticAt_log (T.E.positive hu hz q)).comp (hu.1 q),
      fun a ha => congrArg Real.log (hu.2 a ha)⟩,congrArg Real.log he⟩
  refine ⟨?_,Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · intro z hz
    obtain ⟨u,hu,he⟩ := hh z (Finset.mem_union_left _ (T.E.M.valid.dep hz))
    exact he ▸ T.E.positive hu hz p
  · obtain ⟨u,hu,he⟩ := hh i.val (Finset.mem_union_left _ (Finset.mem_sdiff.mp i.2).1)
    have ht := T.E.equal hu ⟨(freeCoord T.E.f i).analyticAt,fun _ _ => rfl⟩
    exact he.symm.trans (congrFun ht p)
  obtain ⟨u,hu,he⟩ := hh i.val (Finset.mem_union_right _ i.2)
  have ht := T.E.equal hu ⟨(ordinary T.E.f i).analyticAt,fun _ _ => rfl⟩
  exact he.symm.trans (congrFun ht p)
theorem total (h : D.Total) : T.E.Total := by
  intro q
  obtain ⟨a,ha,hx⟩ := h (T.old q)
  let z := (a,T.logWidth q)
  exact ⟨z,T.recover_all q z ha (Prod.ext hx rfl)⟩
end Extension
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Total
section -- module Hilbert16.Insertion.Extra
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
namespace Addition
variable {α : Type} {f : Frame α} {g : Frame (α × ℝ)} (h : Addition f g)
public def extra (_h : Addition f g) := g.ordinary \ (product f).ordinary
public abbrev Extra := ↥h.extra → ℝ
public def more (i : ↥h.extra) : ↥g.ordinary := ⟨i.val,(Finset.mem_sdiff.mp i.2).1⟩
public def take : Y g →L[ℝ] h.Extra := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (h.more i)
public def fill : Y f × h.Extra →L[ℝ] Y g := ContinuousLinearMap.pi fun i =>
  if hi : i.val ∈ (product f).ordinary then
    (ContinuousLinearMap.proj (⟨(Finset.mem_map.mp hi).choose,
      (Finset.mem_map.mp hi).choose_spec.1⟩ : ↥f.ordinary)).comp (ContinuousLinearMap.fst _ _ _)
  else
    (ContinuousLinearMap.proj (⟨i.val,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩ : ↥h.extra)).comp
      (ContinuousLinearMap.snd _ _ _)
theorem project_fill (y : Y f) (u : h.Extra) : h.second (h.fill (y,u)) = y := by
  funext i
  have hi : (h.oldY i).val ∈ (product f).ordinary := Finset.mem_map.mpr ⟨_,i.2,rfl⟩
  change h.fill (y,u) (h.oldY i) = _
  simp only [fill,ContinuousLinearMap.pi_apply,dif_pos hi]
  exact congrArg y (Subtype.ext (lift.injective (Finset.mem_map.mp hi).choose_spec.2))
theorem take_fill (y : Y f) (u : h.Extra) : h.take (h.fill (y,u)) = u := by
  funext i
  have hi : (h.more i).val ∉ (product f).ordinary := (Finset.mem_sdiff.mp i.2).2
  change h.fill (y,u) (h.more i) = _
  simp only [fill,ContinuousLinearMap.pi_apply,dif_neg hi]
  rfl
theorem fill_take (z : Y g) : h.fill (h.second z,h.take z) = z := by
  funext i
  by_cases hi : i.val ∈ (product f).ordinary
  · obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
    have he' : h.oldY ⟨j,hj⟩ = i := Subtype.ext he
    rw [← he']
    exact congrFun (h.project_fill _ _) ⟨j,hj⟩
  exact congrFun (h.take_fill _ _) ⟨i.val,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩
end Addition
theorem Extension.dim_extra {α : Type} {D : System α} {w} (T : Extension D w) :
    Module.finrank ℝ T.add.Extra ≤ 1 := by
  have he : Injective T.add.fill := by
    rintro ⟨x,u⟩ ⟨y,v⟩ hh
    exact Prod.ext (by simpa only [T.add.project_fill] using congrArg T.add.second hh)
      (by simpa only [T.add.take_fill] using congrArg T.add.take hh)
  have h := (LinearMap.finrank_le_finrank_of_injective (f := T.add.fill.toLinearMap) he).trans T.count
  rw [Module.finrank_prod] at h
  exact Nat.le_of_add_le_add_left h
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Extra
section -- module Hilbert16.Insertion.Motion
noncomputable section
open Filter Function Set Asymptotics Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {l k : Filter α} {f : Frame α} {n : ℕ}
public structure Motion (M : Layout f l n) (k : Filter α) : Prop where
  grows : ∀ i, Tendsto (M.scale i) k atTop
  less : ∀ i j, i < j → M.scale i =o[k] M.scale j
  ordinary : ∀ z ∈ f.ordinary, ∃ b, Tendsto z k (𝓝 b)
  below : ∀ i j, ¬ M.dep i → ¬ M.dep j → Below k (M.scale i) (M.scale j) → Below l (M.scale i) (M.scale j)
  log_small : ∀ i j, ¬ M.dep i → ¬ M.dep j → M.anchorLog i =o[l] M.scale j → M.anchorLog i =o[k] M.scale j
namespace Motion
variable {M : Layout f l n} (T : Motion M k) {i j : Fin (n+1)}
include T
theorem small {x y : α → ℝ} (hx : x ∈ f.scales) (hy : y ∈ f.scales) (h : x =o[l] y) : x =o[k] y := by
  obtain ⟨i,hi⟩ := M.index.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := M.index.surjective ⟨y,hy⟩
  have hi' : M.scale i = x := congrArg Subtype.val hi
  have hj' : M.scale j = y := congrArg Subtype.val hj
  rw [← hi',← hj'] at h ⊢
  exact T.less i j ((M.order i j).mpr h)
theorem valid : f.Valid k := by
  refine ⟨⟨?_,?_⟩,M.valid.dep,T.ordinary,fun z hz => ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := M.index.surjective ⟨x,hx⟩
    simpa only [Layout.scale,hi] using T.grows i
  · intro x hx y hy h
    exact (M.valid.scales.order x hx y hy h).imp (T.small hx hy) (T.small hy hx)
  refine Submodule.span_mono ?_ (M.valid.triangular _ hz)
  rintro x ((⟨hx,he⟩ | hx) | hx)
  · exact .inl (.inl ⟨hx,T.small hx (M.valid.dep hz) he⟩)
  · exact .inl (.inr hx)
  exact .inr hx
theorem remainder (h : M.dep i) : (M.anchorLog i - M.coeff i (M.child i) • M.scale (M.child i))
    =o[k] M.scale (M.child i) := by
  have ha : ∃ b, Tendsto (M.background i) k (𝓝 b) := by
    unfold Layout.background
    rw [dif_pos h]
    refine tendsto_of_span ?_ (M.eqn _ h).affine
    rintro z (rfl | hz)
    · exact ⟨1,tendsto_const_nhds⟩
    exact T.ordinary _ hz
  rw [M.relation h]
  exact dominant_sum (littleO_of_bounded (isBigO_const_of_tendsto ha.choose_spec one_ne_zero) (T.grows _))
    (fun j hj hc => T.less _ _ ((M.coeff_le_child hc).lt_of_ne hj))
theorem child (h : M.dep i) : SameHeight k (M.scale i) (M.scale (M.child i)) :=
  sameHeight_of_log (T.grows _) (T.grows _) (T.less _ _ (M.child_lt h)) (bound_of_remainder (T.remainder h))
theorem height : SameHeight k (M.scale i) (M.scale j) → M.block i j := by
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    by_cases hi : M.dep i
    · intro he
      have h := (sameHeight_equivalence k).trans ((sameHeight_equivalence k).symm (T.child hi)) he
      exact (sameHeight_equivalence l).trans (M.child_block hi) (ih _ (M.child_lt hi) h)
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro he
      by_cases hj : M.dep j
      · have h := (sameHeight_equivalence k).trans he (T.child hj)
        exact (sameHeight_equivalence l).trans (ih _ (M.child_lt hj) h)
          ((sameHeight_equivalence l).symm (M.child_block hj))
      exact ⟨T.below _ _ hi hj he.1,T.below _ _ hj hi he.2⟩
theorem saturated [l.NeBot] : f.Saturated k := by
  intro u hu v hv hb
  obtain ⟨i,hi⟩ := M.index.surjective ⟨u,M.valid.dep hu⟩
  obtain ⟨j,hj⟩ := M.index.surjective ⟨v,(Finset.mem_sdiff.mp hv).1⟩
  have hi' : M.scale i = u := congrArg Subtype.val hi
  have hj' : M.scale j = v := congrArg Subtype.val hj
  have hd : M.dep i := by change M.scale i ∈ _; rwa [hi']
  have he : ¬ M.dep j := by change M.scale j ∉ _; rw [hj']; exact (Finset.mem_sdiff.mp hv).2
  rw [← hi',← hj'] at hb ⊢
  have hh := T.height hb
  have ha : M.anchorLog j =o[k] M.scale (M.child i) := by
    by_cases hc : M.dep (M.child i)
    · have hq := (sameHeight_equivalence l).trans ((sameHeight_equivalence l).symm (M.child_block hd)) hh
      exact (log_littleO (T.grows j)).trans (T.less _ _ (M.free_below hc he hq))
    exact T.log_small _ _ he hc ((M.separated_log hd he hh).trans_isBigO (M.log_bigO_child hd))
  exact ha.trans_isBigO (controls_of_remainder (M.coeff_pos hd) (T.grows _) (T.remainder hd)).2
public def equation (d : α → ℝ) (hd : d ∈ f.dependent) : Frame.Equation f k d where
  coeff := (M.eqn _ hd).coeff
  background := (M.eqn _ hd).background
  child := (M.eqn _ hd).child
  positive := (M.eqn _ hd).positive
  height := by
    obtain ⟨i,hi⟩ := M.index.surjective ⟨d,M.valid.dep hd⟩
    have he : M.scale i = d := congrArg Subtype.val hi
    subst d
    exact M.scale_child hd ▸ T.child hd
  smaller := T.small (M.eqn _ hd).child.2 (M.valid.dep hd) (M.eqn _ hd).smaller
  leading y hy hc he := T.small hy (M.eqn _ hd).child.2 ((M.eqn _ hd).leading y hy hc he)
  affine := (M.eqn _ hd).affine
  converges := by
    refine tendsto_of_span ?_ (M.eqn _ hd).affine
    rintro z (rfl | hz)
    · exact ⟨1,tendsto_const_nhds⟩
    exact T.ordinary _ hz
  identity := (M.eqn _ hd).identity
  remainder := by
    obtain ⟨i,hi⟩ := M.index.surjective ⟨d,M.valid.dep hd⟩
    have he : M.scale i = d := congrArg Subtype.val hi
    subst d
    have hh := T.remainder hd
    simp only [Layout.coeff,dif_pos hd,M.scale_child hd] at hh
    exact hh
public def orderedLayout [l.NeBot] [k.NeBot] (hd : f.HeightOrder k) : Layout f k n where
  valid := T.valid
  saturation := T.saturated
  heights := hd
  index := M.index
  order := by
    refine fun i j => ⟨T.less i j,fun he => ?_⟩
    have hn := not_littleO_self (T.grows i)
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact hij
    · exact (hn he).elim
    · exact (hn (he.trans (T.less _ _ hji))).elim
  eqn := T.equation
public def layout [l.NeBot] [k.NeBot] (hd : f.Decided k) : Layout f k n :=
  T.orderedLayout hd.heightOrder
end Motion
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Motion
section -- module Hilbert16.Insertion.Shifted
noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {D : System α} {a : ℕ → α} {c : Y D.f}
public structure Shifted (D : System α) (a : ℕ → α) (c : Y D.f) : Prop where
  active : ∀ᶠ i in atTop, a i ∈ active D.f
  fst : Tendsto (fun i => (read D.f (a i)).1) atTop D.box.free
  snd : Tendsto (fun i => (read D.f (a i)).2) atTop (𝓝 c)
namespace Shifted
variable (S : Shifted D a c)
include S
theorem free {i j} (hi : ¬D.M.dep i) (hj : ¬D.M.dep j) {R : ℝ → ℝ → Prop}
    (hr : ∀ᶠ b in map D.x atTop, R (D.M.scale i b) (D.M.scale j b)) :
    ∀ᶠ b in map a atTop, R (D.M.scale i b) (D.M.scale j b) := by
  have hu : ∀ᶠ z in D.box.free, R (z (D.index hi)) (z (D.index hj)) := hr
  exact S.fst.eventually hu
theorem motion {k : Filter α} [k.NeBot] (hk : k ≤ map a atTop) : Motion D.M k := by
  have ht : Tendsto (read D.f ∘ a) atTop (D.box.free ×ˢ 𝓝 c) :=
    S.fst.prodMk S.snd
  have hn (i : Fin (D.n+1)) : D.W.Z i.rev ∘ (read D.f ∘ a) =ᶠ[atTop] D.M.scale i ∘ a := by
    change D.node i.rev.rev ∘ _ =ᶠ[atTop] _
    rw [Fin.rev_rev]
    exact S.active.mono fun _ h => (D.spec i).2 _ h
  constructor
  · intro i
    apply Tendsto.mono_left _ hk
    rw [tendsto_map'_iff]
    exact ((D.W.grows c _).comp ht).congr' (hn i)
  · intro i j hij
    have he := ((D.W.separated c _ _ (Fin.rev_lt_rev.mpr hij)).comp_tendsto ht).congr' (hn i) (hn j)
    exact IsLittleO.of_bound fun _ hc => hk (he.bound hc)
  · intro u hu
    refine ⟨c ⟨u,hu⟩,Tendsto.mono_left ?_ hk⟩
    rw [tendsto_map'_iff]
    exact tendsto_pi_nhds.mp S.snd ⟨u,hu⟩
  · rintro i j hi hj ⟨r,hr⟩
    rcases D.M.heights _ (D.M.index i).2 _ (D.M.index j).2 r with h|h
    · exact h
    have he : ∀ᶠ x in k, Real.exp^[r] (D.M.scale j x) < D.M.scale i x :=
      hk (S.free hi hj (R := fun x y => Real.exp^[r] y < x) h)
    obtain ⟨_,h₁,h₂⟩ := (hr.and he).exists
    exact (h₁.not_gt h₂).elim
  · intro i j hi hj h
    exact IsLittleO.of_bound fun r hr => hk (S.free hi hj (R := fun x y => ‖Real.log x‖ ≤ r * ‖y‖) (h.bound hr))
theorem subseq : ∃ σ : ℕ → ℕ, StrictMono σ ∧ D.f.Decided (map (a ∘ σ) atTop) := by
  let u := Ultrafilter.of (map a atTop)
  have hu : (u : Filter α) ≤ map a atTop := Ultrafilter.of_le _
  have ht := S.motion hu
  obtain ⟨σ,hm,hh⟩ := (ht.saturated.records ht.valid).extract hu
  exact ⟨σ,hm,(hh inferInstance).2⟩
end Shifted
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Shifted
section -- module Hilbert16.Insertion.Reanchor
noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {D : System α} {q : ℕ → Space D.f}
public structure Reanchor (D : System α) (q : ℕ → Space D.f) where
  total : D.Total
  σ : ℕ → ℕ
  inc : StrictMono σ
  x : ℕ → α
  hit : ∀ i, read D.f (x i) = q (σ i)
  motion : Motion D.M (map x atTop)
  decided : D.f.Decided (map x atTop)
theorem System.reanchor (h : D.Total) {c : Y D.f}
    (ht : Tendsto q atTop (D.box.free ×ˢ 𝓝 c)) : Nonempty (Reanchor D q) := by
  choose a ha he using fun i => h (q i)
  have hq : read D.f ∘ a = q := funext he
  rw [← hq] at ht
  have S : Shifted D a c := ⟨Eventually.of_forall ha,tendsto_fst.comp ht,tendsto_snd.comp ht⟩
  obtain ⟨σ,hs,hd⟩ := S.subseq
  have hk : map (a ∘ σ) atTop ≤ map a atTop := by rw [← map_map]; exact map_mono hs.tendsto_atTop
  exact ⟨h,σ,hs,a ∘ σ,fun _ => he _,S.motion hk,hd⟩
namespace Reanchor
variable (R : Reanchor D q)
public abbrev shifted : System α := ⟨D.f,R.x,D.n,R.motion.layout R.decided,
  Eventually.of_forall fun _ => by exact mem_of_superset univ_mem (fun p _ => R.total p)⟩
theorem exact_node (i : Fin (D.n+1)) : R.shifted.node i = D.node i :=
  D.equal (R.shifted.spec i) (D.spec i)
theorem mono (a : Exponent (D.n+1)) : R.shifted.W.monomial a = D.W.monomial a := by
  have he : R.shifted.W.Z = D.W.Z := funext fun j => R.exact_node j.rev
  exact congrArg (fun (Z : Fin (D.n+1) → Space D.f → ℝ) z =>
    Real.exp (-(∑ i, ofLex a i • Z i) z)) he
end Reanchor
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Reanchor
section -- module Hilbert16.Reexpansion.Depth
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type} (l : Filter ι)
public def depths : Filter (ℕ × ι) := atTop.bind fun n => map (Prod.mk n) l
theorem at_depth {p : ℕ × ι → Prop} :
    (∀ᶠ q in depths l, p q) ↔ (∀ᶠ n in atTop, ∀ᶠ i in l, p (n,i)) := eventually_bind
theorem anchors : Tendsto Prod.snd (depths l) l :=
  fun _ h => (at_depth l).mpr (Eventually.of_forall fun _ => h)
theorem orders : Tendsto Prod.fst (depths l) atTop :=
  fun _ h => (at_depth l).mpr (Eventually.mono h fun _ hi => Eventually.of_forall fun _ => hi)
theorem choose {J : Type} [Finite J] {p : J → ℕ × ι → Prop}
    (h : ∀ j, ∀ᶠ q in depths l, p j q) : ∃ n, ∀ᶠ i in l, ∀ j, p j (n,i) :=
  ((at_depth l).mp (eventually_all.mpr h)).exists
variable {l} (D : Floor l)
public abbrev lifts := D.pull (anchors l)
variable {E : Type} [NormedAddCommGroup E] {v : ℕ × ι → E}
/-- Constants chosen after the depth cost one extra power.
The exponent itself must have been fixed before the depth. -/
theorem uniform_bound {k : ℕ}
    (h : ∀ᶠ n in atTop, ∃ C : ℝ, ∀ᶠ i in l, ‖v (n,i)‖ * D.r i ^ k ≤ C) :
    (lifts D).Moderate v := by
  refine ⟨k+1,1,one_pos,(at_depth l).mpr ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨C,hC⟩ := hn
  have ht : Tendsto (fun i => C*D.r i) l (𝓝 0) := by simpa using D.zero.const_mul C
  filter_upwards [D.pos,hC,ht.eventually (eventually_le_nhds zero_lt_one)] with i hi hc ht
  change ‖v (n,i)‖ * D.r i^(k+1) ≤ 1
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc hi.le).trans ht
/-- A remainder of increasing order, allowing constants
depending arbitrarily on the depth. -/
theorem uniform_error {e : ℕ → ℕ} (he : Tendsto e atTop atTop)
    (h : ∀ᶠ n in atTop, ∃ C : ℝ, ∀ᶠ i in l, ‖v (n,i)‖ ≤ C * D.r i ^ e n) :
    (lifts D).Negligible v := by
  intro k
  apply (at_depth l).mpr
  filter_upwards [h,he.eventually_ge_atTop (k+1)] with n hn he
  obtain ⟨C,hC⟩ := hn
  have ht : Tendsto (fun i => |C| * D.r i) l (𝓝 0) := by simpa using D.zero.const_mul |C|
  filter_upwards [D.valid,hC,ht.eventually (eventually_le_nhds zero_lt_one)] with i hi hc ht
  calc
    _ ≤ C * D.r i ^ e n := hc
    _ ≤ |C| * D.r i^(k+1) := mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hi.1.le hi.2 he)
      (pow_nonneg hi.1.le _) (abs_nonneg _)
    _ ≤ _ := by
      rw [pow_succ',← mul_assoc]
      exact mul_le_of_le_one_left (pow_nonneg hi.1.le _) ht
theorem enough {J : Type} [Finite J] {f : J → ℕ × ι → E}
    (h : ∀ j, (lifts D).Negligible (f j)) (k : J → ℕ) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ᶠ i in l, ∀ j, ‖f j (n,i)‖ ≤ D.r i ^ k j := by
  have ht := (at_depth l).mp (eventually_all.mpr fun j => h j (k j))
  exact ((eventually_ge_atTop N).and ht).exists
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Depth
section -- module Hilbert16.Reexpansion.Rate
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion
open Implicit Flags Elimination
variable {ι : Type} {l : Filter ι} (D : Floor l) {U : ι → ℝ}
variable {X E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ι → X} {f : X → E} {p : X → ℝ} {a b t : ℝ} {k : ℕ}
public def clock := fun i => -Real.log (D.r i)
theorem time : Tendsto (clock D) l atTop :=
  Flags.negative_log_grows D.zero (D.pos.mono fun _ hi => hi.ne')
theorem weight (n : ℕ) : ∀ᶠ i in l, Real.exp (-(n:ℝ)*clock D i) = D.r i ^ n := by
  filter_upwards [D.pos] with i hi
  rw [clock,neg_mul_neg,Real.exp_nat_mul,Real.exp_log hi]
omit [NormedSpace ℝ E] in
theorem increasing {v : ℕ × ι → E} {e : ℕ → ℝ} (he : Tendsto e atTop atTop)
    (h : ∀ᶠ n in atTop, Rate l (clock D) (e n) (fun i => v (n,i))) :
    (lifts D).Negligible v := by
  intro k
  apply (at_depth l).mpr
  filter_upwards [h,he.eventually_gt_atTop (k:ℝ)] with n hn he
  filter_upwards [hn k he,weight D k] with i hi hw
  exact hi.trans_eq hw
omit [NormedSpace ℝ E] in
theorem decreasing {v : ℕ × ι → E} (h : ∀ᶠ n in atTop, Rate l (clock D) a (fun i => v (n,i))) :
    (lifts D).Moderate v := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-a)
  refine ⟨k,1,one_pos,(at_depth l).mpr ?_⟩
  filter_upwards [h] with n hn
  filter_upwards [hn (-k:ℝ) (by linarith),weight D k] with i hi hw
  change ‖v (n,i)‖ * D.r i^k ≤ 1
  rw [← hw]
  refine (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,neg_neg,neg_mul,add_neg_cancel,Real.exp_zero]
theorem discharge (h : JetRate l U x t k a f) (ht : 0 ≤ t) : JetRate l U x 0 k (a-k*t) f := by
  induction k generalizing E a with
  | zero => simpa only [Nat.cast_zero,zero_mul,sub_zero,JetRate] using h
  | succ k ih =>
    refine ⟨h.1.weaken (sub_le_self _ (by positivity)),h.2.1,?_⟩
    rw [sub_zero,show a-↑(k+1)*t = (a-t)-k*t by push_cast; ring]
    exact ih h.2.2
theorem charge (hb : JetRate l U x 0 k b f) (ha : Rate l U a (f ∘ x)) (ht : 0 ≤ t)
    (hc : a - t ≤ b) : JetRate l U x t k a f := by
  cases k with
  | zero => exact ha
  | succ k => exact ⟨ha,hb.2.1,(hb.2.2.charge ht).weaken (by linarith)⟩
theorem power (hU : Tendsto U l atTop) (h : JetRate l U x t k a p) (n : ℕ) :
    JetRate l U x t k ((n:ℝ)*a) (p^n) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; exact JetRate.const hU 1
  | succ n ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.bilin h hU (ContinuousLinearMap.mul ℝ ℝ)
theorem leading_factor (hU : Tendsto U l atTop) (hp : JetRate l U x t k a p)
    (hf : JetRate l U x 0 k b f) (ht : 0 ≤ t) (n : ℕ) :
    JetRate l U x 0 k ((n:ℝ)*a+b-k*t) (fun q => p q ^ n • f q) :=
  discharge ((power hU hp n).bilin (hf.charge ht) hU (ContinuousLinearMap.lsmul ℝ ℝ)) ht
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Rate
section -- module Hilbert16.Reexpansion.Control
noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Floor
variable {ι : Type} {l : Filter ι} {D : Floor l}
  {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : ι → E}
theorem Negligible.moderate (h : D.Negligible f) : D.Moderate f :=
  moderate_of_bounded (B := 1) (by simpa using h 0)
theorem negligible_of_zero (h : ∀ᶠ i in l, f i = 0) : D.Negligible f := by
  intro k
  filter_upwards [h,D.pos] with i hi hp
  rw [hi,norm_zero]
  positivity
theorem Negligible.of_le {g : ι → F} (h : D.Negligible f) (he : ∀ᶠ i in l, ‖g i‖ ≤ ‖f i‖) :
    D.Negligible g := fun k => (he.and (h k)).mono fun _ hi => hi.1.trans hi.2
theorem Negligible.neg (h : D.Negligible f) : D.Negligible (fun i => -f i) :=
  h.of_le (Eventually.of_forall fun _ => (norm_neg _).le)
theorem Negligible.add (h : D.Negligible f) (k : D.Negligible g) :
    D.Negligible (fun i => f i + g i) := by
  intro n
  filter_upwards [D.pos,D.zero.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)),
    h (n+1),k (n+1)] with i hp ht hf hg
  apply (norm_add_le _ _).trans ((add_le_add hf hg).trans ?_)
  rw [pow_succ,← mul_add]
  exact mul_le_of_le_one_right (pow_nonneg hp.le _) (by linarith)
theorem Moderate.neg (h : D.Moderate f) : D.Moderate (fun i => -f i) :=
  h.of_le (Eventually.of_forall fun _ => (norm_neg _).le)
end Hilbert16.Elimination.Floor
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type} {l : Filter ι}
  {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
public structure Compared (D : Floor l) (f g : ι → E) : Prop where
  bound : D.Moderate f
  error : D.Negligible (fun i => f i - g i)
namespace Compared
variable {D : Floor l} {f g u v : ι → E}
theorem right (h : Compared D f g) : D.Moderate g :=
  (h.bound.add h.error.moderate.neg).congr (Eventually.of_forall fun i => by dsimp; abel)
theorem symm (h : Compared D f g) : Compared D g f :=
  ⟨h.right,by simpa only [neg_sub] using h.error.neg⟩
theorem trans (h : Compared D f g) (k : Compared D g u) : Compared D f u :=
  ⟨h.bound,(h.error.add k.error).congr (Eventually.of_forall fun i => by dsimp; abel)⟩
theorem same (hb : D.Moderate f) : Compared D f f :=
  ⟨hb,Floor.negligible_of_zero (Eventually.of_forall fun _ => sub_self _)⟩
theorem const (v : E) : Compared D (fun _ => v) (fun _ => v) := same (Floor.moderate_const v)
theorem congr (h : Compared D f g) (he : f =ᶠ[l] u) (hg : g =ᶠ[l] v) : Compared D u v :=
  ⟨h.bound.congr he,h.error.congr (he.sub hg)⟩
theorem add (h : Compared D f g) (k : Compared D u v) :
    Compared D (fun i => f i+u i) (fun i => g i+v i) :=
  ⟨h.bound.add k.bound,(h.error.add k.error).congr (Eventually.of_forall fun _ => by dsimp; abel)⟩
theorem inverse {R : Type} [NormedRing R] {u v : ι → R} (h : Compared D u v)
    (hu : ∀ᶠ i in l, IsUnit (u i)) (hv : ∀ᶠ i in l, IsUnit (v i))
    (hr : D.Moderate (Ring.inverse ∘ u)) (hs : D.Moderate (Ring.inverse ∘ v)) :
    Compared D (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  let t := fun i => Ring.inverse (u i) * (v i - u i)
  have h₁ := h.symm.error.product (z := t) hr (Eventually.of_forall fun _ =>
    (norm_mul_le _ _).trans_eq (mul_comm _ _))
  have h₂ := h₁.product (z := fun i => t i * Ring.inverse (v i)) hs (Eventually.of_forall fun _ =>
    norm_mul_le _ _)
  refine ⟨hr,h₂.congr ?_⟩
  filter_upwards [hu,hv] with i hi hj
  exact (Ring.inverse_sub_inverse (iff_of_true hi hj)).symm
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
theorem apply {L M : ι → E →L[ℝ] F} (h : Compared D L M) (k : Compared D f g) :
    Compared D (fun i => L i (f i)) (fun i => M i (g i)) := by
  have h₁ := h.error.product (z := fun i => (L i - M i) (f i)) k.bound
    (Eventually.of_forall fun i => (L i-M i).le_opNorm _)
  have h₂ := k.error.product (z := fun i => M i (f i-g i)) h.right
    (Eventually.of_forall fun i => ((M i).le_opNorm _).trans_eq (mul_comm _ _))
  exact ⟨h.bound.apply k.bound,(h₁.add h₂).congr (Eventually.of_forall fun i => by simp)⟩
theorem linear (h : Compared D f g) (L : E →L[ℝ] F) : Compared D (L ∘ f) (L ∘ g) :=
  (const L).apply h
theorem bilin {u v : ι → F} (h : Compared D f g) (k : Compared D u v) (L : E →L[ℝ] F →L[ℝ] G) :
    Compared D (fun i => L (f i) (u i)) (fun i => L (g i) (v i)) := (h.linear L).apply k
end Compared
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Control
section -- module Hilbert16.Reexpansion.Schur
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.Schur
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
public abbrev Block (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := (E × ℝ) →L[ℝ] (E × ℝ)
variable (L : Block E)
public def left : E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ _ _).comp (L.comp (ContinuousLinearMap.inl ℝ _ _))
public def old := Ring.inverse (left L)
public def tangent := (- old L (L (0,1)).1,(1:ℝ))
public def sigma := (L (tangent L)).2
public def horizontal : Block E :=
  (ContinuousLinearMap.inl ℝ _ _).comp ((old L).comp (ContinuousLinearMap.fst ℝ _ _))
public def residual : (E × ℝ) →L[ℝ] ℝ :=
  (sigma L)⁻¹ • ((ContinuousLinearMap.snd ℝ _ _).comp (1-L*horizontal L))
public def restore : Block E := horizontal L + (residual L).smulRight (tangent L)
theorem evaluate (v) : restore L v = (old L v.1,0) +
    ((v.2 - (L (old L v.1,0)).2) / sigma L) • tangent L := by
  rw [div_eq_inv_mul]
  rfl
variable {L} (hu : IsUnit (left L))
include hu
theorem left_old (v) : (L (old L v,0)).1 = v :=
  congrArg (fun h : E →L[ℝ] E => h v) (Ring.mul_inverse_cancel _ hu)
theorem old_left (v) : old L (L (v,0)).1 = v :=
  congrArg (fun h : E →L[ℝ] E => h v) (Ring.inverse_mul_cancel _ hu)
theorem fixed : L (tangent L) = (0,sigma L) := by
  refine Prod.ext ?_ (by rfl)
  rw [show tangent L = (0,1) - (old L (L (0,1)).1,0) by simp [tangent],map_sub]
  change (L (0,1)).1 - (L (old L (L (0,1)).1,0)).1 = 0
  rw [left_old hu,sub_self]
theorem split (v : E × ℝ) : v = (old L (L v).1,0) + v.2 • tangent L := by
  have he : v = (v.1,0) + v.2 • (0,1) := by ext <;> simp
  have h : old L (L v).1 = v.1 + v.2 • old L (L (0,1)).1 := by
    nth_rw 1 [he]
    rw [map_add,map_smul]
    change old L ((L (v.1,0)).1 + v.2 • (L (0,1)).1) = _
    rw [map_add,map_smul,old_left hu]
  rw [h]
  ext <;> simp [tangent]
theorem right (hs : sigma L ≠ 0) : L * restore L = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change L (restore L v) = v
  rw [evaluate,map_add,map_smul,fixed hu]
  exact Prod.ext (by simp [left_old hu]) (by simp [hs])
theorem back (hs : sigma L ≠ 0) : restore L * L = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change restore L (L v) = v
  have he := congrArg (Prod.snd ∘ L) (split hu v)
  simp only [comp_apply,map_add,map_smul,fixed hu] at he
  change (L v).2 = (L (old L (L v).1,0)).2 + v.2 * sigma L at he
  rw [evaluate,he,add_sub_cancel_left,mul_div_cancel_right₀ _ hs]
  exact (split hu v).symm
theorem inverse (hs : sigma L ≠ 0) : IsUnit L ∧ Ring.inverse L = restore L := by
  let u : (Block E)ˣ := ⟨L,restore L,right hu hs,back hu hs⟩
  exact ⟨⟨u,rfl⟩,Ring.inverse_unit u⟩
end Hilbert16.Reexpansion.Schur
end
end -- module Hilbert16.Reexpansion.Schur
section -- module Hilbert16.Reexpansion.SchurBound
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.Schur
open Elimination
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Block E)
public def bound := 1 + ‖old L‖ * ‖L‖
theorem bound_pos : 0 < bound L := by unfold bound; positivity
theorem tangent_bound : ‖tangent L‖ ≤ bound L := by
  rw [tangent,Prod.norm_def,norm_neg,norm_one]
  have h : ‖(L (0,1)).1‖ ≤ ‖L‖ := by
    simpa using (norm_fst_le _).trans (L.le_opNorm (0,1))
  exact max_le (((old L).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)))
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
theorem norm_bound : ‖restore L‖ ≤ ‖old L‖ + |(sigma L)⁻¹| * bound L ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let z : E × ℝ := (old L v.1,0)
  have hz : ‖z‖ ≤ ‖old L‖ * ‖v‖ := by
    simp only [z,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact ((old L).le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  have hu : ‖(L z).2‖ ≤ ‖L‖ * (‖old L‖ * ‖v‖) :=
    (norm_snd_le _).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
  have hv : |v.2 - (L z).2| ≤ bound L * ‖v‖ := by
    apply ((norm_sub_le _ _).trans (add_le_add (norm_snd_le v) hu)).trans_eq
    unfold bound
    ring
  rw [evaluate]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,div_eq_inv_mul,abs_mul,add_mul]
  apply add_le_add hz
  calc
    _ ≤ |(sigma L)⁻¹| * (bound L * ‖v‖) * bound L := mul_le_mul
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) (tangent_bound L)
      (norm_nonneg _) (by have := bound_pos L; positivity)
    _ = _ := by ring
variable {ι : Type} {l : Filter ι} {D : Floor l} {T : ι → Block E}
theorem controlled (hu : ∀ᶠ i in l, IsUnit (left (T i))) (h₁ : D.Moderate T)
    (h₂ : D.Moderate (old ∘ T)) (h₃ : D.Visible (sigma ∘ T)) :
    (∀ᶠ i in l, IsUnit (T i)) ∧ D.Moderate (Ring.inverse ∘ T) := by
  have h := (hu.and h₃.nonzero).mono fun i hi => inverse hi.1 hi.2
  refine ⟨h.mono fun _ hi => hi.1,?_⟩
  have mul {f g : ι → ℝ} (hf : D.Moderate f) (hg : D.Moderate g) :
      D.Moderate (fun i => f i * g i) :=
    hf.product hg (Eventually.of_forall fun _ => (norm_mul _ _).le)
  have hb : D.Moderate (bound ∘ T) := (Floor.moderate_const 1).add (mul h₂.norm h₁.norm)
  apply (h₂.norm.add (mul h₃.inverse.norm (mul hb hb))).of_le
  filter_upwards [h] with i hi
  change ‖Ring.inverse (T i)‖ ≤ |‖old (T i)‖ + |(sigma (T i))⁻¹| * (bound (T i) * bound (T i))|
  rw [hi.2,← pow_two]
  exact (norm_bound _).trans (le_abs_self _)
end Hilbert16.Reexpansion.Schur
end
end -- module Hilbert16.Reexpansion.SchurBound
section -- module Hilbert16.Reexpansion.Transverse
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.Schur
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public abbrev Slot (E F : Type) := (E × ℝ) × (F × ℝ)
variable (P : E × ℝ → E × ℝ) (R : E × ℝ → F) (L : Slot E F → ℝ)
  (x : E × ℝ)
public def record := fderiv ℝ R x (tangent (fderiv ℝ P x))
public def arguments := (P x,R x,x.2)
public def width := Real.exp (L (arguments P R x))
public def feedback := fderiv ℝ L (arguments P R x) ((0,1),0,0)
public def direct := fderiv ℝ L (arguments P R x) (0,0,1)
public def error := fderiv ℝ L (arguments P R x) (0,record P R x,0)
variable {P R L x} {a : ℝ → ℝ} {c : ℝ}
public structure Rule (P : E × ℝ → E × ℝ) (R : E × ℝ → F) (L : Slot E F → ℝ)
    (a : ℝ → ℝ) (x : E × ℝ) : Prop where
  map : DifferentiableAt ℝ P x
  data : DifferentiableAt ℝ R x
  log : DifferentiableAt ℝ L (arguments P R x)
  unit : IsUnit (left (fderiv ℝ P x))
  equation : ∀ᶠ y in 𝓝 x, (P y).2 = a y.2 * width P R L y
theorem Rule.identity (H : Rule P R L a x) (ha : HasDerivAt a c x.2) :
    (1 - (P x).2 * feedback P R L x) * sigma (fderiv ℝ P x) =
      width P R L x * (c + a x.2 * (direct P R L x + error P R L x)) := by
  let Q := fderiv ℝ P x
  let D := fderiv ℝ L (arguments P R x)
  let J := ContinuousLinearMap.snd ℝ E ℝ
  let M := Q.prod ((fderiv ℝ R x).prod J)
  have h₁ : HasFDerivAt (arguments P R) M x :=
    H.map.hasFDerivAt.prodMk (H.data.hasFDerivAt.prodMk J.hasFDerivAt)
  have h₂ := (H.log.hasFDerivAt.comp x h₁).exp
  have h₃ := (ha.comp_hasFDerivAt x J.hasFDerivAt).mul h₂
  have h₄ := (J.hasFDerivAt.comp x H.map.hasFDerivAt).unique (h₃.congr_of_eventuallyEq H.equation)
  have he := congrArg (fun U : (E × ℝ) →L[ℝ] ℝ => U (tangent Q)) h₄
  have hd : M (tangent Q) = sigma Q • (((0,1),0,0) : Slot E F) + (0,0,1) + (0,record P R x,0) := by
    change (Q (tangent Q),record P R x,(1:ℝ)) = _
    rw [fixed H.unit]
    simp [Q]
  change sigma Q = a x.2 * (width P R L x * D (M (tangent Q))) + width P R L x * (c * 1) at he
  rw [hd,map_add,map_add,map_smul] at he
  change sigma Q = a x.2 * (width P R L x * (sigma Q * feedback P R L x +
    direct P R L x + error P R L x)) + width P R L x * (c * 1) at he
  rw [H.equation.self_of_nhds]
  linear_combination he
theorem Rule.rescale (H : Rule P R L id x) (hd : direct P R L x = 0)
    (hn : 1 - (P x).2 * feedback P R L x ≠ 0) :
    sigma (fderiv ℝ P x) = width P R L x * (1 + x.2 * error P R L x) / (1 - (P x).2 * feedback P R L x) := by
  rw [eq_div_iff hn,mul_comm]
  simpa only [hd,zero_add,id_eq] using H.identity (hasDerivAt_id x.2)
theorem Rule.promote {ε : ℝ} (H : Rule P R L (fun _ => ε) x)
    (hn : 1 - (P x).2 * feedback P R L x ≠ 0) :
    sigma (fderiv ℝ P x) = (P x).2 * (direct P R L x + error P R L x) / (1 - (P x).2 * feedback P R L x) := by
  rw [eq_div_iff hn,mul_comm,H.identity (hasDerivAt_const x.2 ε),H.equation.self_of_nhds]
  ring
end Hilbert16.Reexpansion.Schur
end
end -- module Hilbert16.Reexpansion.Transverse
section -- module Hilbert16.Reexpansion.Condition
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.Schur
open Elimination Implicit
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
section
variable {P : E × ℝ → E × ℝ} {R : E × ℝ → F} {L : Slot E F → ℝ}
  {x : E × ℝ} {a : ℝ → ℝ} {c : ℝ}
theorem Rule.lower (H : Rule P R L a x) (ha : HasDerivAt a c x.2)
    (hc : 1 ≤ |c + a x.2 * direct P R L x|) (he : |a x.2 * error P R L x| ≤ 1/2)
    (hf : |(P x).2 * feedback P R L x| ≤ 1/2) :
    width P R L x / 4 ≤ |sigma (fderiv ℝ P x)| := by
  let u := c + a x.2 * direct P R L x
  let v := a x.2 * error P R L x
  have hu : 1/2 ≤ |u + v| := by
    have h := abs_sub (u+v) v
    rw [add_sub_cancel_right] at h
    linarith
  have hh : |1 - (P x).2*feedback P R L x| ≤ 2 := by
    have := abs_sub 1 ((P x).2*feedback P R L x)
    rw [abs_one] at this
    linarith
  have hw : 0 < width P R L x := Real.exp_pos _
  have hp := congrArg abs (H.identity ha)
  rw [abs_mul,abs_mul,abs_of_pos hw,mul_add,← add_assoc] at hp
  have h₁ := mul_le_mul_of_nonneg_right hh (abs_nonneg (sigma (fderiv ℝ P x)))
  have h₂ := mul_le_mul_of_nonneg_left hu hw.le
  dsimp [u,v] at h₂
  linarith
end
variable {ι : Type} {l : Filter ι} {D : Floor l} {x : ι → E × ℝ}
  {P : ι → E × ℝ → E × ℝ} {R : ι → E × ℝ → F} {L : ι → Slot E F → ℝ}
  {a : ι → ℝ → ℝ} {c : ι → ℝ}
theorem conditioned (h : ∀ᶠ i in l, Rule (P i) (R i) (L i) (a i) (x i) ∧
      HasDerivAt (a i) (c i) (x i).2 ∧ 1 ≤ |c i + a i (x i).2 * direct (P i) (R i) (L i) (x i)|)
    (he : Tendsto (fun i => a i (x i).2 * error (P i) (R i) (L i) (x i)) l (𝓝 0))
    (hf : Tendsto (fun i => (P i (x i)).2 * feedback (P i) (R i) (L i) (x i)) l (𝓝 0))
    (hw : D.Visible (fun i => width (P i) (R i) (L i) (x i)))
    (hp : D.Moderate (fun i => fderiv ℝ (P i) (x i)))
    (ho : D.Moderate (fun i => old (fderiv ℝ (P i) (x i)))) :
    (∀ᶠ i in l, IsUnit (fderiv ℝ (P i) (x i))) ∧
      D.Moderate (fun i => Ring.inverse (fderiv ℝ (P i) (x i))) := by
  refine controlled (h.mono fun _ hi => hi.1.unit) hp ho ?_
  have hd : D.Visible (fun _ => (1/4:ℝ)) := Floor.visible_of_limit tendsto_const_nhds (by norm_num)
  apply (hw.mul hd).of_le
  have hv : |(0:ℝ)| < 1/2 := by norm_num
  filter_upwards [h,he.abs.eventually (eventually_le_nhds hv),hf.abs.eventually (eventually_le_nhds hv)]
    with i hi he hf
  change |width _ _ _ _ * (1/4)| ≤ |sigma _|
  have hw' : 0 < width (P i) (R i) (L i) (x i) * (1/4:ℝ) := mul_pos (Real.exp_pos _) (by norm_num)
  rw [abs_of_pos hw',one_div,← div_eq_mul_inv]
  exact hi.1.lower hi.2.1 hi.2.2 he hf
end Hilbert16.Reexpansion.Schur
end
end -- module Hilbert16.Reexpansion.Condition
section -- module Hilbert16.Reexpansion.Jets
noncomputable section
open Function Filter Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type} {l : Filter ι}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public abbrev read (f : ι → X → E) (x : ι → X) := fun i => f i (x i)
public abbrev derivative (f : ι → X → E) := fun i => fderiv ℝ (f i)
public abbrev compose (g : ι → E → F) (f : ι → X → E) := fun i => g i ∘ f i
public def Near (l : Filter ι) (x : ι → X) (f : ι → X → E) : Prop :=
  ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), DifferentiableAt ℝ (f i) z
public def Agrees (l : Filter ι) (x : ι → X) (f g : ι → X → E) : Prop :=
  ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] g i
public def Jets (D : Floor l) (x y : ι → X) (k : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f g : ι → X → Y) : Prop :=
  match k with
  | 0 => Compared D (read f x) (read g y)
  | k+1 => Compared D (read f x) (read g y) ∧ Near l x f ∧ Near l y g ∧
      Jets D x y k (derivative f) (derivative g)
variable {D : Floor l} {x y : ι → X} {k : ℕ}
  {f g h j : ι → X → E}
theorem Agrees.deriv (he : Agrees l x f g) : Agrees l x (derivative f) (derivative g) := by
  filter_upwards [he] with i hi
  filter_upwards [eventually_eventually_nhds.mpr hi] with z hz
  exact Filter.EventuallyEq.fderiv_eq hz
theorem Near.congr (h : Near l x f) (he : Agrees l x f g) : Near l x g := by
  filter_upwards [h,he] with i hi he
  filter_upwards [hi,eventually_eventually_nhds.mpr he] with z hz he
  exact hz.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)
theorem Near.has {df : ι → X → X →L[ℝ] E}
    (h : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (f i) (df i z) z) :
    Near l x f ∧ Agrees l x df (derivative f) :=
  ⟨h.mono fun _ hi => hi.mono fun _ hz => hz.differentiableAt,
    h.mono fun _ hi => hi.mono fun _ hz => hz.fderiv.symm⟩
namespace Jets
theorem value (h : Jets D x y k f g) : Compared D (read f x) (read g y) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1
theorem symm (h : Jets D x y k f g) : Jets D y x k g f := by
  induction k generalizing E with
  | zero => exact h.value.symm
  | succ k ih => exact ⟨h.1.symm,h.2.2.1,h.2.1,ih h.2.2.2⟩
theorem trans {z : ι → X} (h₁ : Jets D x y k f g) (h₂ : Jets D y z k g h) : Jets D x z k f h := by
  induction k generalizing E with
  | zero => exact h₁.value.trans h₂.value
  | succ k ih => exact ⟨h₁.1.trans h₂.1,h₁.2.1,h₂.2.2.1,ih h₁.2.2.2 h₂.2.2.2⟩
theorem lower (h : Jets D x y (k+1) f g) : Jets D x y k f g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩
theorem congr (hf : Jets D x y k f g) (he : Agrees l x f h) (he' : Agrees l y g j) :
    Jets D x y k h j := by
  induction k generalizing E with
  | zero => exact hf.value.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds)
  | succ k ih =>
    exact ⟨hf.1.congr (he.mono fun _ hi => hi.eq_of_nhds) (he'.mono fun _ hi => hi.eq_of_nhds),
      hf.2.1.congr he,hf.2.2.1.congr he',ih hf.2.2.2 he.deriv he'.deriv⟩
theorem construct {df dg : ι → X → X →L[ℝ] E} (h : Compared D (read f x) (read g y))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (f i) (df i z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt (g i) (dg i z) z)
    (hd : Jets D x y k df dg) : Jets D x y (k+1) f g :=
  ⟨h,(Near.has hf).1,(Near.has hg).1,hd.congr (Near.has hf).2 (Near.has hg).2⟩
theorem const (c : E) : Jets D x y k (fun _ _ => c) (fun _ _ => c) := by
  induction k generalizing E with
  | zero => exact Compared.const c
  | succ k ih =>
    exact construct (Compared.const c)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (Eventually.of_forall fun i => Eventually.of_forall fun z => hasFDerivAt_const c z)
      (ih 0)
end Jets
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Jets
section -- module Hilbert16.Reexpansion.Operations
noncomputable section
open Function Filter Topology
namespace Hilbert16.Reexpansion.Jets
open Elimination
variable {ι : Type} {l : Filter ι}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D : Floor l} {x y : ι → X} {k : ℕ} {f g h j : ι → X → E} {u v : ι → X → F}
theorem add (hf : Jets D x y k f g) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => f w z + h w z) (fun w z => g w z + j w z) := by
  induction k generalizing E with
  | zero => exact hf.value.add hh.value
  | succ k ih =>
    refine construct (hf.1.add hh.1) ?_ ?_ (ih hf.2.2.2 hh.2.2.2)
    · filter_upwards [hf.2.1, hh.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
    · filter_upwards [hf.2.2.1, hh.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
theorem linear (hf : Jets D x y k f g) (L : E →L[ℝ] F) :
    Jets D x y k (fun w z => L (f w z)) (fun w z => L (g w z)) := by
  induction k generalizing E F with
  | zero => exact hf.value.linear L
  | succ k ih =>
    refine construct (hf.1.linear L) ?_ ?_ (ih hf.2.2.2 (ContinuousLinearMap.compL ℝ X E F L))
    · exact hf.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
    · exact hf.2.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
theorem neg (hf : Jets D x y k f g) :
    Jets D x y k (fun w z => -f w z) (fun w z => -g w z) :=
  hf.linear (-ContinuousLinearMap.id ℝ E)
theorem sub {h j : ι → X → E} (hf : Jets D x y k f g) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => f w z - h w z) (fun w z => g w z - j w z) := by
  simpa only [sub_eq_add_neg] using hf.add (hh.neg)
theorem bilin (hf : Jets D x y k f g) (hv : Jets D x y k u v)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Jets D x y k (fun w z => L (f w z) (u w z)) (fun w z => L (g w z) (v w z)) := by
  induction k generalizing E F G with
  | zero => exact hf.value.bilin hv.value L
  | succ k ih =>
    have h₁ := ih (hf.lower.linear L) hv.2.2.2 (ContinuousLinearMap.compL ℝ X F G)
    have h₂ := ih (hv.lower.linear L.flip) hf.2.2.2 (ContinuousLinearMap.compL ℝ X E G)
    refine construct (hf.1.bilin hv.1 L) ?_ ?_ (h₁.add h₂)
    · filter_upwards [hf.2.1,hv.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
    · filter_upwards [hf.2.2.1,hv.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
theorem clmComp {b c : ι → X → F →L[ℝ] G} {h j : ι → X → E →L[ℝ] F}
    (hb : Jets D x y k b c) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => (b w z).comp (h w z)) (fun w z => (c w z).comp (j w z)) :=
  hb.bilin hh (ContinuousLinearMap.compL ℝ E F G)
theorem clmProd {b c : ι → X → E →L[ℝ] F} {h j : ι → X → E →L[ℝ] G}
    (hb : Jets D x y k b c) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => (b w z).prod (h w z)) (fun w z => (c w z).prod (j w z)) := by
  let i := ContinuousLinearMap.inl ℝ F G
  let j' := ContinuousLinearMap.inr ℝ F G
  have he (b : ι → X → E →L[ℝ] F) (h : ι → X → E →L[ℝ] G) :
      (fun w z => (b w z).prod (h w z)) = fun w z => i.comp (b w z) + j'.comp (h w z) := by
    funext w z
    ext t <;> simp [i,j']
  rw [he,he]
  exact ((const i).clmComp hb).add ((const j').clmComp hh)
private theorem chain {b : ι → E → F} (hb : Near l (read f x) b) (hf : Near l x f) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (b i ∘ f i) ((fderiv ℝ (b i) (f i z)).comp (fderiv ℝ (f i) z)) z := by
  filter_upwards [hb,hf] with i h₁ h₂
  have hd : DifferentiableAt ℝ (f i) (x i) := h₂.self_of_nhds
  filter_upwards [hd.continuousAt.eventually h₁,h₂] with z hz hw
  exact hz.hasFDerivAt.comp z hw.hasFDerivAt
/-- No growth estimate is needed on the argument values. -/
theorem comp_succ {b c : ι → E → F} (hb : Jets D (read f x) (read g y) (k+1) b c)
    (hf : Near l x f) (hg : Near l y g)
    (hd : Jets D x y k (derivative f) (derivative g)) :
    Jets D x y (k+1) (compose b f) (compose c g) := by
  induction k generalizing F with
  | zero =>
    have h : Jets D x y 0 (compose (derivative b) f) (compose (derivative c) g) := hb.2.2.2
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd)
  | succ k ih =>
    have h := ih hb.2.2.2 hd.lower
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd)
theorem comp {b c : ι → E → F} (hb : Jets D (read f x) (read g y) k b c)
    (hf : Jets D x y k f g) :
    Jets D x y k (compose b f) (compose c g) := by
  cases k with
  | zero => exact hb
  | succ k => exact hb.comp_succ hf.2.1 hf.2.2.1 hf.2.2.2
end Hilbert16.Reexpansion.Jets
end
end -- module Hilbert16.Reexpansion.Operations
section -- module Hilbert16.Reexpansion.Implicit
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type} {l : Filter ι} {D : Floor l}
variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x y : ι → X} {k : ℕ}
section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {f g : ι → X → R}
private theorem inverse_derivative (hf : Near l x f) (hu : ∀ᶠ i in l, IsUnit (f i (x i))) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (Ring.inverse ∘ f i)
        ((-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f i z)) (Ring.inverse (f i z))).comp
          (fderiv ℝ (f i) z)) z := by
  filter_upwards [hf,hu] with i hi hu
  have hc : ContinuousAt (f i) (x i) := hi.self_of_nhds.continuousAt
  filter_upwards [hi,hc.eventually (Units.isOpen.eventually_mem hu)] with z hd hunit
  have hj : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f i z)) (Ring.inverse (f i z))) (f i z) := by
    obtain ⟨v,hv⟩ := hunit
    rw [← hv,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse v
  exact hj.comp z hd.hasFDerivAt
theorem Jets.inverse (h : Jets D x y k f g)
    (hu : ∀ᶠ i in l, IsUnit (f i (x i))) (hv : ∀ᶠ i in l, IsUnit (g i (y i)))
    (hr : D.Moderate (Ring.inverse ∘ read f x)) (hs : D.Moderate (Ring.inverse ∘ read g y)) :
    Jets D x y k (fun i => Ring.inverse ∘ f i) (fun i => Ring.inverse ∘ g i) := by
  induction k with
  | zero => exact h.value.inverse hu hv hr hs
  | succ k ih =>
    have hi := ih h.lower
    have hm := (hi.bilin hi (ContinuousLinearMap.mulLeftRight ℝ R)).neg
    exact construct hi.value (inverse_derivative h.2.1 hu) (inverse_derivative h.2.2.1 hv)
      (hm.clmComp h.2.2.2)
end
variable {s t : ι → X → E} {K L : ι → X × E → E}
public abbrev graph (s : ι → X → E) := fun i => Implicit.graph (s i)
theorem Near.graph (hs : Near l x s) : Near l x (graph s) ∧
    Agrees l x (fun i p => (ContinuousLinearMap.id ℝ X).prod (derivative s i p)) (derivative (graph s)) :=
  Near.has (hs.mono fun _ hi => hi.mono fun p hp => (hasFDerivAt_id p).prodMk hp.hasFDerivAt)
theorem Jets.graph {b c : ι → X × E → F}
    (hb : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) k b c)
    (hs : Jets D x y k s t) :
    Jets D x y k (compose b (Reexpansion.graph s)) (compose c (Reexpansion.graph t)) := by
  cases k with
  | zero => exact hb
  | succ k =>
    obtain ⟨h₁,e₁⟩ := hs.2.1.graph
    obtain ⟨h₂,e₂⟩ := hs.2.2.1.graph
    exact hb.comp_succ h₁ h₂ (((const (ContinuousLinearMap.id ℝ X)).clmProd hs.2.2.2).congr e₁ e₂)
public structure Solved (D : Floor l) (x : ι → X) (K : ι → X × E → E) (s : ι → X → E) : Prop where
  regular : ∀ᶠ i in l, ∀ᶠ p in 𝓝 (x i), Implicit.RegularAt (K i) (s i) p
  loss : D.Moderate (fun i => Ring.inverse (ds (K i) (x i,s i (x i))))
theorem Solved.unit (h : Solved D x K s) : ∀ᶠ i in l, IsUnit (ds (K i) (x i,s i (x i))) :=
  h.regular.mono fun _ hi => hi.self_of_nhds.invertible
theorem Jets.implicit [CompleteSpace E] (hs : Solved D x K s) (ht : Solved D y L t)
    (h₀ : Compared D (read s x) (read t y))
    (hK : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) k
      (derivative K) (derivative L)) : Jets D x y (k+1) s t := by
  have step (n : ℕ) (h : Jets D x y n s t)
      (hK : Jets D (read (Reexpansion.graph s) x) (read (Reexpansion.graph t) y) n
        (derivative K) (derivative L)) : Jets D x y (n+1) s t := by
    have hd := hK.graph h
    have hi := hd.clmComp (const (ContinuousLinearMap.inr ℝ X E))
    have hj := hd.clmComp (const (ContinuousLinearMap.inl ℝ X E))
    have ha := hi.inverse hs.unit ht.unit hs.loss ht.loss
    exact construct h₀ (hs.regular.mono fun _ hi => hi.mono fun _ h => h.derivative)
      (ht.regular.mono fun _ hi => hi.mono fun _ h => h.derivative) (ha.clmComp hj).neg
  induction k with
  | zero => exact step 0 h₀ hK
  | succ k ih => exact step (k+1) (ih hK.lower) hK
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Implicit
section -- module Hilbert16.Reexpansion.Reverse
noncomputable section
open Function Filter Topology
namespace Hilbert16.Reexpansion
open Flags TrialSegment Implicit
variable {X E Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ι : Type} {l : Filter ι} {x : ι → X} {U : ι → ℝ}
public structure Segment (X E Y : Type) where
  base : X → E
  pivot : X → ℝ
  direction : E
  leaf : E → Y
namespace Segment
variable (S : Segment X E Y)
public def path (q : ℝ × X) := S.base q.2 + q.1 • (S.pivot q.2 • S.direction)
public def derivative : ℕ → E → Y
  | 0 => S.leaf
  | j+1 => fun y => fderiv ℝ (derivative j) y S.direction
public def tower (j : ℕ) (q : ℝ × X) := S.pivot q.2 ^ j • S.derivative j (S.path q)
public def goal := cut 1 (S.tower 0)
public def approximation (N : ℕ) := cut 1 (poly S.tower N)
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem target (y : X) : S.goal y = S.leaf (S.base y + S.pivot y • S.direction) := by
  simp [goal,cut,tower,derivative,path]
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem coefficients (N : ℕ) (y : X) :
    S.approximation N y = ∑ j ∈ Finset.range N, (S.pivot y^j / j.factorial) • S.derivative j (S.base y) := by
  simp [approximation,cut,poly,divided,tower,path,smul_smul,div_eq_mul_inv,mul_comm]
variable [CompleteSpace Y]
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem analytic_jet (j : ℕ) {v : E} (hf : AnalyticAt ℝ S.leaf v) :
    AnalyticAt ℝ (S.derivative j) v := by
  induction j with
  | zero => exact hf
  | succ j ih => exact ((ContinuousLinearMap.apply ℝ Y S.direction).analyticAt _).comp ih.fderiv
public structure Valid (q : ℝ × X) : Prop where
  base : AnalyticAt ℝ S.base q.2
  pivot : AnalyticAt ℝ S.pivot q.2
  leaf : AnalyticAt ℝ S.leaf (S.path q)
variable {S} {q : ℝ × X}
omit [CompleteSpace Y] in
theorem Valid.path (h : S.Valid q) : AnalyticAt ℝ S.path q :=
  (h.base.comp analyticAt_snd).add (analyticAt_fst.smul ((h.pivot.comp analyticAt_snd).smul analyticAt_const))
theorem Valid.tower (h : S.Valid q) (n : ℕ) : AnalyticAt ℝ (S.tower n) q :=
  ((h.pivot.comp analyticAt_snd).pow n).smul ((S.analytic_jet n h.leaf).comp h.path)
theorem Valid.dt (h : S.Valid q) (n : ℕ) : dt (S.tower n) q = S.tower (n+1) q := by
  have hd : HasDerivAt (fun t => S.path (t,q.2)) (S.pivot q.2 • S.direction) q.1 := by
    simpa only [id_eq,one_smul,Segment.path] using
      ((hasDerivAt_id q.1).smul_const (S.pivot q.2 • S.direction)).const_add (S.base q.2)
  have hh := ((S.analytic_jet n h.leaf).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1 hd).const_smul
    (S.pivot q.2 ^ n)
  have he := (TrialSegment.hasDerivAt (h.tower n).differentiableAt).unique hh
  simpa only [Segment.tower,derivative,pow_succ,map_smul,smul_smul] using he
variable [CompleteSpace E]
theorem Valid.near (h : S.Valid q) : ∀ᶠ r in 𝓝 q, S.Valid r := by
  filter_upwards [continuous_snd.continuousAt.eventually h.base.eventually_analyticAt,
    continuous_snd.continuousAt.eventually h.pivot.eventually_analyticAt,
    h.path.continuousAt.eventually h.leaf.eventually_analyticAt] with r hb hp hf
  exact ⟨hb,hp,hf⟩
variable {N k : ℕ} {a b t : ℝ}
theorem estimate (hv : ∀ᶠ i in zone l, S.Valid (sample x i)) (hU : Tendsto U l atTop)
    (hp : JetRate (zone l) (U ∘ Prod.fst) (sample x) t k a (constantAlong S.pivot)) (ht : 0 ≤ t)
    (hf : Bounds l U x k b (S.derivative N ∘ S.path)) :
    JetRate l U x 0 k ((N:ℝ)*a+b-k*t) (S.goal - S.approximation N) :=
  taylor_endpoint S.tower hU N (fun j _ => hv.mono fun _ h => (h.tower j).contDiffAt)
    (fun j _ => hv.mono fun _ h => h.near.mono fun _ hz => hz.dt j)
    (leading_factor (hU.comp tendsto_fst) hp hf ht N)
end Segment
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Reverse
section -- module Hilbert16.Reexpansion.Comparison
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination Flags TrialSegment
variable {ι : Type} {l : Filter ι} (D : Floor l)
variable {X E Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {x : ℕ → ι → X} {a : ℝ} {k : ℕ} {e : ℕ → ℝ} {f g : ℕ → X → E}
public abbrev points (x : ℕ → ι → X) (p : ℕ × ι) := x p.1 p.2
public abbrev family (f : ℕ → X → E) (p : ℕ × ι) := f p.1
theorem bounded (h : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k a (f n)) :
    Jets (lifts D) (points x) (points x) k (family f) (family f) := by
  induction k generalizing E a with
  | zero => exact Compared.same (decreasing D h)
  | succ k ih =>
    have h₁ : Near (depths l) (points x) (family f) := (at_depth l).mpr (h.mono fun _ hn => hn.2.1)
    exact ⟨Compared.same (decreasing D (h.mono fun _ hn => hn.1)),h₁,h₁,
      ih (f := derivative f) (h.mono fun _ hn => hn.2.2)⟩
theorem error (he : Tendsto e atTop atTop)
    (h : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k (e n) (f n)) :
    Jets (lifts D) (points x) (points x) k (family f) (fun _ _ => 0) := by
  have hh {Y : Type} [NormedAddCommGroup Y] {v : ℕ × ι → Y}
      (hv : ∀ᶠ n in atTop, Implicit.Rate l (clock D) (e n) (fun i => v (n,i))) :
      Compared (lifts D) v (fun _ => 0) := by
    have ht := increasing D he hv
    exact ⟨ht.moderate,by simpa only [sub_zero] using ht⟩
  induction k generalizing E with
  | zero => exact hh h
  | succ k ih =>
    have h₁ : Near (depths l) (points x) (family f) := (at_depth l).mpr (h.mono fun _ hn => hn.2.1)
    have h₂ : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k (e n) (derivative f n) := by
      filter_upwards [h] with n hn
      simpa only [sub_zero] using hn.2.2
    exact Jets.construct (hh (h.mono fun _ hn => hn.1))
      (h₁.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt)
      (Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const 0 z) (ih h₂)
theorem compare (he : Tendsto e atTop atTop)
    (hb : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k a (f n))
    (h : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k (e n) (f n-g n)) :
    Jets (lifts D) (points x) (points x) k (family f) (family g) := by
  have hh := (bounded D hb).sub (error D (f := f-g) he h).symm
  simpa only [sub_zero,Pi.sub_apply,sub_sub_cancel,family] using hh
/-- This statement allows the sampled points to depend on
the depth. The rescaling exponent and all three rate losses
are chosen before the depth. -/
theorem Segment.reexpand [CompleteSpace E] [CompleteSpace Y] {S : Segment X E Y} {b c t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t)
    (hv : ∀ᶠ n in atTop, ∀ᶠ i in zone l, S.Valid (sample (x n) i))
    (hp : ∀ᶠ n in atTop, JetRate (zone l) (clock D ∘ Prod.fst) (sample (x n)) t k a (constantAlong S.pivot))
    (hf : ∀ᶠ n in atTop, Bounds l (clock D) (x n) k b (S.derivative n ∘ S.path))
    (hg : ∀ᶠ n in atTop, Bounds l (clock D) (x n) k c (S.tower 0)) :
    Jets (lifts D) (points x) (points x) k (fun _ => S.goal) (family S.approximation) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)*a + b - k*t) atTop atTop := by
    simp only [sub_eq_add_neg,add_assoc]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const ha).atTop_add tendsto_const_nhds
  refine compare D (f := fun _ => S.goal) hh
    (hg.mono fun _ h => h.restrict (time D) ⟨zero_le_one,le_rfl⟩) ?_
  filter_upwards [hv,hp,hf] with n hv hp hf
  exact Segment.estimate hv (time D) hp ht hf
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Comparison
section -- module Hilbert16.Reexpansion.Shift
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type} {l : Filter ι}
variable {X E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Floor l} {x y : ι → X} {k : ℕ} {f g : ι → X → E}
public def Step (D : Floor l) (x y : ι → X) (g : ι → X → E) : Prop :=
  ∃ C : ι → ℝ, D.Moderate C ∧ ∀ᶠ i in l, ∀ z ∈ segment ℝ (x i) (y i),
    DifferentiableAt ℝ (g i) z ∧ ‖derivative g i z‖ ≤ C i
public def Steps (D : Floor l) (x y : ι → X) (k : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : ι → X → Y) : Prop :=
  match k with
  | 0 => Step D x y g
  | n+1 => Step D x y g ∧ Near l y g ∧ Steps D x y n (derivative g)
theorem Step.move (h : Step D x y g) (he : D.Negligible (fun i => x i - y i)) :
    D.Negligible (fun i => g i (x i) - g i (y i)) := by
  obtain ⟨C,hc,h⟩ := h
  refine he.product hc ?_
  filter_upwards [h] with i hi
  have hu := (convex_segment (x i) (y i)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1) (fun z hz => (hi z hz).2)
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  exact hu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans_eq (mul_comm _ _))
theorem Jets.move (he : D.Negligible (fun i => x i - y i)) (h : Jets D x x k f g)
    (hs : Steps D x y k g) : Jets D x y k f g := by
  have hv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : ι → X → Y}
      (h : Compared D (read f x) (read g x)) (hs : Step D x y g) :
      Compared D (read f x) (read g y) := h.trans ⟨h.right,hs.move he⟩
  induction k generalizing E with
  | zero => exact hv h hs
  | succ k ih => exact ⟨hv h.1 hs.1,h.2.1,hs.2.1,ih h.2.2.2 hs.2.2⟩
variable {K L : ι → X × E → E} {s t : ι → X → E}
/-- The local inverse bound is measured at the two actual
roots. This is also valid with a varying Newton inverse. -/
public def PairBound (D : Floor l) (x : ι → X) (L : ι → X × E → E) (s t : ι → X → E) : Prop :=
  ∃ C : ι → ℝ, D.Moderate C ∧ ∀ᶠ i in l,
    ‖s i (x i) - t i (x i)‖ ≤ ‖L i (x i,s i (x i)) - L i (x i,t i (x i))‖ * ‖C i‖
theorem root_compare [CompleteSpace E] (hs : Solved D x K s) (ht : Solved D x L t)
    (hv : D.Moderate (read s x)) (hb : PairBound D x L s t)
    (he : Jets D (read (graph s) x) (read (graph s) x) (k+1) K L)
    (hd : Steps D (read (graph s) x) (read (graph t) x) k (derivative L)) :
    Jets D x x (k+1) s t := by
  obtain ⟨C,hc,hb⟩ := hb
  have hh : D.Negligible (fun i => s i (x i) - t i (x i)) := by
    apply he.1.error.product hc
    filter_upwards [hb,hs.regular,ht.regular] with i hi hs ht
    have he := hs.self_of_nhds.eqn.self_of_nhds
    have hh := ht.self_of_nhds.eqn.self_of_nhds
    simpa only [read,graph,Implicit.graph,he,hh,sub_zero,zero_sub,norm_neg] using hi
  have ha : D.Negligible (fun i => read (graph s) x i - read (graph t) x i) :=
    hh.of_le (Eventually.of_forall fun i => by simp [read,graph,Implicit.graph,Prod.norm_def])
  exact Jets.implicit hs ht ⟨hv,hh⟩ (Jets.move ha he.2.2.2 hd)
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Shift
section -- module Hilbert16.Reexpansion.Stability
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type} {l : Filter ι} {D : Floor l}
variable {R : Type} [NormedRing R] [CompleteSpace R]
theorem stable_inverse {a b : R} (h : IsUnit a) (he : ‖Ring.inverse a * (a-b)‖ ≤ 1/2) :
    IsUnit b ∧ ‖Ring.inverse b‖ ≤ 2 * ‖Ring.inverse a‖ := by
  have hu : IsUnit (1 - Ring.inverse a * (a-b)) :=
    isUnit_one_sub_of_norm_lt_one (he.trans_lt (by norm_num))
  have hv : IsUnit b := by
    have hw := h.mul hu
    rwa [mul_sub,mul_one,← mul_assoc,Ring.mul_inverse_cancel _ h,one_mul,sub_sub_self] at hw
  have hp := (norm_mul_le (Ring.inverse a * (a-b)) (Ring.inverse b)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [mul_sub,Ring.inverse_mul_cancel _ h,sub_mul,one_mul,mul_assoc,
    Ring.mul_inverse_cancel _ hv,mul_one] at hp
  exact ⟨hv,by linarith [norm_sub_norm_le (Ring.inverse b) (Ring.inverse a)]⟩
theorem Compared.stability {u v : ι → R} (h : Compared D u v)
    (hu : ∀ᶠ i in l, IsUnit (u i)) (hr : D.Moderate (Ring.inverse ∘ u)) :
    (∀ᶠ i in l, IsUnit (v i)) ∧ Compared D (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  let t := fun i => Ring.inverse (u i) * (u i - v i)
  have ht : D.Negligible t := h.error.product hr (Eventually.of_forall fun _ =>
    (norm_mul_le _ _).trans_eq (mul_comm _ _))
  have ht₀ : Tendsto t l (𝓝 0) := squeeze_zero_norm' (by simpa only [pow_one] using ht 1) D.zero
  have hz := ht₀.norm.eventually (eventually_le_nhds (by simp : ‖(0:R)‖ < 1/2))
  have hi := (hu.and hz).mono fun i hi => stable_inverse hi.1 hi.2
  have hv := hi.mono fun _ h => h.1
  refine ⟨hv,h.inverse hu hv hr ?_⟩
  apply (hr.norm.add hr.norm).of_le
  filter_upwards [hi] with i hi
  change ‖Ring.inverse (v i)‖ ≤ |‖Ring.inverse (u i)‖ + ‖Ring.inverse (u i)‖|
  rw [← two_mul]
  exact hi.2.trans (le_abs_self _)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem Jets.stability [NormedAlgebra ℝ R] {x y : ι → X} {k : ℕ} {f g : ι → X → R}
    (h : Jets D x y k f g) (hu : ∀ᶠ i in l, IsUnit (f i (x i)))
    (hr : D.Moderate (Ring.inverse ∘ read f x)) :
    (∀ᶠ i in l, IsUnit (g i (y i))) ∧
      Jets D x y k (fun i => Ring.inverse ∘ f i) (fun i => Ring.inverse ∘ g i) := by
  obtain ⟨hv,hi⟩ := h.value.stability hu hr
  exact ⟨hv,h.inverse hu hv hr hi.right⟩
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Stability
section -- module Hilbert16.Reexpansion.Records
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.Schur
open Elimination
variable {E F X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type} {l : Filter ι} {D : Floor l} {k : ℕ}
section
variable {x y : ι → X} {A B : ι → X → Block E}
theorem left_jets (h : Jets D x y k A B) :
    Jets D x y k (fun i => left ∘ A i) (fun i => left ∘ B i) :=
  (Jets.const (ContinuousLinearMap.fst ℝ E ℝ)).clmComp
    (h.clmComp (Jets.const (ContinuousLinearMap.inl ℝ E ℝ)))
theorem tangent_jets [CompleteSpace E] (h : Jets D x y k A B)
    (hu : ∀ᶠ i in l, IsUnit (left (A i (x i)))) (ho : D.Moderate (old ∘ read A x)) :
    (∀ᶠ i in l, IsUnit (left (B i (y i)))) ∧
      Jets D x y k (fun i => tangent ∘ A i) (fun i => tangent ∘ B i) := by
  obtain ⟨hv,hi⟩ := (left_jets h).stability hu ho
  let U := ContinuousLinearMap.fst ℝ E ℝ
  let e : E × ℝ := (0,1)
  let V := ContinuousLinearMap.inl ℝ E ℝ
  have hb := (h.linear (ContinuousLinearMap.apply ℝ (E × ℝ) e)).linear U
  have hd := ((hi.bilin hb (ContinuousLinearMap.id ℝ (E →L[ℝ] E))).neg.linear V).add (Jets.const e)
  have he (T : Block E) : V (- old T (U (T e))) + e = tangent T := by
    simp [V,U,e,tangent]
  exact ⟨hv,hd.congr (Eventually.of_forall fun i => Eventually.of_forall fun z => he (A i z))
    (Eventually.of_forall fun i => Eventually.of_forall fun z => he (B i z))⟩
end
variable [CompleteSpace E] {x y : ι → E × ℝ}
  {P Q : ι → E × ℝ → E × ℝ} {R S : ι → E × ℝ → F}
theorem record_jets (h : Jets D x y k (derivative P) (derivative Q))
    (hr : Jets D x y k (derivative R) (derivative S))
    (hu : ∀ᶠ i in l, IsUnit (left (fderiv ℝ (P i) (x i))))
    (ho : D.Moderate (old ∘ read (derivative P) x)) :
    Jets D x y k (fun i => record (P i) (R i)) (fun i => record (Q i) (S i)) :=
  hr.bilin (tangent_jets h hu ho).2 (ContinuousLinearMap.id ℝ ((E × ℝ) →L[ℝ] F))
theorem record_small (h : Compared D (read (derivative P) x) (read (derivative Q) y))
    (hr : Compared D (read (derivative R) x) (read (derivative S) y))
    (hu : ∀ᶠ i in l, IsUnit (left (fderiv ℝ (P i) (x i))))
    (ho : D.Moderate (old ∘ read (derivative P) x))
    (he : D.Negligible (fun i => record (P i) (R i) (x i))) :
    D.Negligible (fun i => record (Q i) (S i) (y i)) := by
  have ht := (record_jets (k := 0) h hr hu ho).value.symm.error
  exact (ht.add he).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
end Hilbert16.Reexpansion.Schur
end
end -- module Hilbert16.Reexpansion.Records
section -- module Hilbert16.Reexpansion.Uniform
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι E : Type} {l : Filter ι}
public def overFilter (l : Filter ι) (s : ι → Set E) := l.bind fun i => map (Prod.mk i) (𝓟 (s i))
theorem over_iff {s : ι → Set E} {p : ι × E → Prop} :
    (∀ᶠ q in overFilter l s, p q) ↔ (∀ᶠ i in l, ∀ y ∈ s i, p (i,y)) := eventually_bind
theorem base (l : Filter ι) (s : ι → Set E) : Tendsto Prod.fst (overFilter l s) l :=
  fun _ h => over_iff.mpr (Eventually.mono h fun _ hi _ _ => hi)
theorem section_limit {s : ι → Set E} {y : ι → E} (h : ∀ᶠ i in l, y i ∈ s i) :
    Tendsto (fun i => (i,y i)) l (overFilter l s) := fun _ h' =>
  ((over_iff.mp h').and h).mono fun _ hi => hi.1 _ hi.2
public abbrev overFloor (D : Floor l) (s : ι → Set E) := D.pull (base l s)
variable {D : Floor l} {F : Type} [NormedAddCommGroup F] {f : ι → F}
theorem _root_.Hilbert16.Elimination.Floor.Moderate.coeff_one (h : D.Moderate f) :
    ∃ k : ℕ, ∀ᶠ i in l, ‖f i‖ * D.r i ^ k ≤ 1 := by
  obtain ⟨k,c,_,hc⟩ := h
  have ht : Tendsto (fun i => c * D.r i) l (𝓝 0) := by simpa using D.zero.const_mul c
  refine ⟨k+1,?_⟩
  filter_upwards [D.pos,hc,ht.eventually (eventually_le_nhds zero_lt_one)] with i hp hc ht
  rw [pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc hp.le).trans ht
theorem fixed_zero {v : ℕ × ι → F} (hv : (lifts D).Negligible v) :
    ∀ᶠ n in atTop, Tendsto (fun i => v (n,i)) l (𝓝 0) := by
  filter_upwards [(at_depth l).mp (hv 1)] with n hn
  exact squeeze_zero_norm' (hn.mono fun _ hi => hi.trans_eq (pow_one _)) D.zero
/-- A power bound holds on a product neighbourhood of the
anchor and the ordinary base point. This one neighbourhood
also works at every nearby ordinary target. -/
theorem nearby_zero [TopologicalSpace E] {b : E} {v : ℕ × (ι × E) → F}
    (hv : (lifts (D.pull (tendsto_fst : Tendsto Prod.fst (l ×ˢ 𝓝 b) l))).Negligible v) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 b, Tendsto (fun q => v (n,q)) (l ×ˢ 𝓝 y) (𝓝 0) := by
  filter_upwards [(at_depth _).mp (hv 1)] with n hn
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hn
  filter_upwards [eventually_eventually_nhds.mpr hV] with y hy
  apply squeeze_zero_norm' _ (D.zero.comp tendsto_fst)
  filter_upwards [tendsto_fst.eventually hU,tendsto_snd.eventually hy] with q hu hv
  exact (h ⟨hu,hv⟩).trans_eq (pow_one _)
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Uniform
section -- module Hilbert16.Reexpansion.Newton
noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} {l : Filter ι}
public def balls (D : Floor l) (x : ι → E) (a : ℕ) := fun i => closedBall (x i) (D.r i ^ a)
public def jac (f : ι → E → E) (q : ι × E) := fderiv ℝ (f q.1) q.2
public def inv (f : ι → E → E) (x : ι → E) := Ring.inverse ∘ read (derivative f) x
public structure Reference (D : Floor l) (x : ι → E) (a : ℕ) (f : ι → E → E) : Prop where
  unit : ∀ᶠ i in l, IsUnit (fderiv ℝ (f i) (x i))
  loss : D.Moderate (inv f x)
  smooth : ∀ᶠ q in overFilter l (balls D x a), ContDiffAt ℝ 2 (f q.1) q.2
  second : (overFloor D (balls D x a)).Moderate (fun q => iteratedFDeriv ℝ 2 (f q.1) q.2)
public structure Trial (D : Floor l) (x : ι → E) (a : ℕ) (f g : ι → E → E) : Prop where
  diff : ∀ᶠ q in overFilter l (balls D x a), DifferentiableAt ℝ (g q.1) q.2
  error : (overFloor D (balls D x a)).Negligible (fun q => jac g q - jac f q)
variable {D : Floor l} {x p : ι → E} {a : ℕ} {f g : ι → E → E}
theorem Reference.radius (h : Reference D x a f) : ∃ N : ℕ, a < N ∧
    ∀ g, Trial D x a f g → ∀ᶠ i in l, Newton (g i) (inv f x i) (x i) (D.r i ^ N) := by
  obtain ⟨b,hb⟩ := h.second.coeff_one
  obtain ⟨c,hc⟩ := h.loss.coeff_one
  refine ⟨a+b+c+1,by omega,fun g hg => ?_⟩
  filter_upwards [D.pos,D.zero.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4)),
    h.unit,hc,over_iff.mp (h.smooth.and hb),over_iff.mp (hg.diff.and (hg.error (c+1)))]
    with i hi ht hu hc hb he
  have hj : Injective (inv f x i) := by
    have hr : LeftInverse (fderiv ℝ (f i) (x i)) (inv f x i) :=
      fun v => congrArg (fun J : E →L[ℝ] E => J v) (Ring.mul_inverse_cancel _ hu)
    exact hr.injective
  have hs : closedBall (x i) (D.r i ^ (a+b+c+1)) ⊆ balls D x a i :=
    closedBall_subset_closedBall (pow_le_pow_of_le_one hi.le (by linarith) (by omega))
  exact newton_nat (b := b) (c := c) (N := a+b+c+1) hi ht (by omega) hj
    (Ring.inverse_mul_cancel _ hu) hc (fun y hy => hb y (hs hy)) (fun y hy => he y (hs hy))
public def cost (A : ι → E →L[ℝ] E) (g : ι → E → E) (x p : ι → E) :=
  fun i => ‖A i (p i - g i (x i))‖
theorem cost_bound {A : ι → E →L[ℝ] E} (h : D.Moderate A)
    (he : D.Negligible (fun i => p i - g i (x i))) : D.Negligible (cost A g x p) := by
  apply he.product h
  exact Eventually.of_forall fun i => by
    rw [cost,norm_norm]
    exact ((A i).le_opNorm _).trans_eq (mul_comm _ _)
theorem negligible_half {v : ι → ℝ} (h : D.Negligible v) (k : ℕ) :
    ∀ᶠ i in l, v i < D.r i ^ k / 2 := by
  filter_upwards [h (k+1),D.pos,D.zero.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))]
    with i he hi ht
  rw [pow_succ] at he
  refine ((le_abs_self _).trans he).trans_lt ?_
  rw [div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hi k)
/-- The same corrected inputs work simultaneously for all
orders in the filter sense. -/
theorem solve [CompleteSpace E] {N : ℕ} {A : ι → E →L[ℝ] E}
    (h : ∀ᶠ i in l, Newton (g i) (A i) (x i) (D.r i ^ N))
    (he : D.Negligible (cost A g x p)) :
    ∃ y : ι → E, D.Negligible (fun i => y i - x i) ∧ ∀ᶠ i in l,
      y i ∈ ball (x i) (D.r i ^ N) ∧ g i (y i) = p i ∧ dist (y i) (x i) ≤ 2 * cost A g x p i := by
  classical
  let Q := fun i v => v ∈ ball (x i) (D.r i ^ N) ∧ g i v = p i ∧ dist v (x i) ≤ 2 * cost A g x p i
  have hs : ∀ᶠ i in l, ∃ v, Q i v := (h.and (negligible_half he N)).mono fun i hi => hi.1.solve hi.2
  let y := fun i => Classical.epsilon (Q i)
  have hy : ∀ᶠ i in l, Q i (y i) := hs.mono fun _ hi => Classical.epsilon_spec hi
  refine ⟨y,fun k => ?_,hy⟩
  filter_upwards [hy,negligible_half he k] with i hi hk
  rw [← dist_eq_norm]
  exact hi.2.2.trans (by linarith)
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Newton
section -- module Hilbert16.Reexpansion.Lifts
noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination Box Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
public structure Family (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : ((B.X × A.E) × ℝ) ≃L[ℝ] (D.X × D.Y)
  model : ℕ × ℕ → D.X × D.Y → D.X × D.Y
  forward : ℕ → D.X × D.Y → (B.X × A.E) × ℝ
  width : ℕ → D.Scalar
  floor : HitFloor
  order : ℕ
namespace Family
variable (T : Family C D)
public abbrev L := lifts T.floor
public abbrev init (_T : Family C D) := fun p : ℕ × ℕ => D.atHit p.2
public abbrev target := fun p : ℕ × ℕ => T.J (A.rest.atHit (T.σ p.2),A.w F m (T.σ p.2))
public abbrev trial := fun p : ℕ × ℕ => T.J ∘ T.forward p.1
public abbrev localSet := balls T.L T.init T.order
public structure Bounds : Prop where
  model : Reference T.L T.init T.order T.model
  trial : Trial T.L T.init T.order T.model T.trial
  error : T.L.Negligible (fun p => T.target p - T.trial p (T.init p))
  unit : ∀ᶠ q in overFilter (depths atTop) T.localSet, T.width q.1.1 q.2 ≠ 0
public def Matches (n : ℕ) (q : ℕ × ℕ → D.X × D.Y) (H : Correction D) (R : Calibrated C H.box) : Prop :=
  H.q = (fun i => q (n,i)) ∧ R.σ = T.σ ∧ R.forward = T.forward n ∧ R.width = T.width n
variable {T}
theorem Bounds.correct (h : T.Bounds) : ∃ q : ℕ × ℕ → D.X × D.Y,
    T.L.Negligible (fun p => q p - T.init p) ∧
    ∀ᶠ n in atTop, ∃ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R := by
  obtain ⟨N,hN,hn⟩ := h.model.radius
  have hb := hn T.trial h.trial
  have he := cost_bound h.model.loss h.error
  obtain ⟨q,hq,hs⟩ := solve hb he
  have hr : Tendsto (fun i => T.floor.r i ^ N) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : N ≠ 0)] using T.floor.zero.pow N
  refine ⟨q,hq,?_⟩
  filter_upwards [(at_depth _).mp hb,(at_depth _).mp (negligible_half he N),
    (at_depth _).mp hs,(at_depth _).mp (over_iff.mp h.unit),fixed_zero hq] with n hb he hs hu hz
  let M : Approximate C D := {
    σ := T.σ
    inc := T.inc
    J := T.J
    forward := T.forward n
    width := T.width n
    radius := fun i => T.floor.r i ^ N
    inverse := fun i => inv T.model T.init (n,i)
    small := hr
    ball := hb
    defect := he
    unit := by
      filter_upwards [T.floor.valid,hu] with i hi hu
      intro z hz
      exact hu z (closedBall_subset_closedBall (pow_le_pow_of_le_one hi.1.le hi.2 hN.le)
        (ball_subset_closedBall hz)) }
  let H : Correction D := ⟨fun i => q (n,i), by
    simpa only [init,norm_zero,← dist_eq_norm,dist_comm] using hz.norm⟩
  have hc : M.Calibrates H := hs.mono fun i hi => ⟨hi.1,T.J.injective hi.2.1,hi.2.2⟩
  exact ⟨H,M.lift hc,rfl,rfl,rfl,rfl⟩
end Family
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Lifts
section -- module Hilbert16.Reexpansion.Slices
noncomputable section
open Filter Set Function Metric Topology
namespace Hilbert16.Reexpansion
open Elimination
variable (D : Box) (L : HitFloor)
public abbrev sliced := L.pull (tendsto_fst : Tendsto Prod.fst D.slices atTop)
public abbrev double := lifts (sliced D L)
public def forget (p : ℕ × (ℕ × D.Y)) := (p.1,p.2.1)
theorem forget_limit : Tendsto (forget D) (depths D.slices) (depths atTop) := by
  intro s hs
  refine (at_depth _).mpr ?_
  exact ((at_depth _).mp hs).mono fun _ h => tendsto_fst.eventually h
public def moved (q : ℕ × ℕ → D.X × D.Y) (p : ℕ × (ℕ × D.Y)) := ((q (forget D p)).1,p.2.2)
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D L}
public def freeMap (f : ℕ → D.X × D.Y → E) (p : ℕ × (ℕ × D.Y)) (x : D.X) := f p.1 (x,p.2.2)
public structure Slopes (D : Box) (L : HitFloor) (f : ℕ → D.X × D.Y → E) : Prop where
  bound : ∃ N : ℕ, ∃ C : ℕ × (ℕ × D.Y) → ℝ, (double D L).Moderate C ∧
    ∀ᶠ p in depths D.slices, ∀ x ∈ closedBall (D.x p.2.1) (L.r p.2.1 ^ N),
      DifferentiableAt ℝ (freeMap f p) x ∧ ‖fderiv ℝ (freeMap f p) x‖ ≤ C p
public structure Sample (D : Box) (L : HitFloor) (f : ℕ → D.X × D.Y → E) (g : ℕ × D.Y → E) : Prop where
  error : (double D L).Negligible (fun p => f p.1 (D.slice p.2) - g p.2)
  slopes : Slopes D L f
variable {q : ℕ × ℕ → D.X × D.Y} {f : ℕ → D.X × D.Y → E} {g : ℕ × D.Y → E}
  (hq : (lifts L).Negligible (fun p => q p - D.atHit p.2))
include hq
theorem free_shift : (double D L).Negligible (fun p => (moved D q p).1 - D.x p.2.1) :=
  (hq.pull (forget_limit D)).of_le (Eventually.of_forall fun p =>
    norm_fst_le (q (forget D p) - D.atHit p.2.1))
theorem Slopes.move (hs : Slopes D L f) :
    (double D L).Negligible (fun p => f p.1 (moved D q p) - f p.1 (D.slice p.2)) := by
  let x := fun p => (moved D q p).1
  let y := fun p : ℕ × (ℕ × D.Y) => D.x p.2.1
  obtain ⟨N,C,hc,h⟩ := hs.bound
  have he : (double D L).Negligible (fun p => x p - y p) := free_shift hq
  have hd : Step (double D L) x y (freeMap f) := by
    refine ⟨C,hc,?_⟩
    filter_upwards [h,he N,(double D L).pos] with p h he hp
    have hx : x p ∈ closedBall (y p) (L.r p.2.1 ^ N) := by rw [mem_closedBall,dist_eq_norm]; exact he
    have hu := (convex_closedBall (y p) (L.r p.2.1 ^ N)).segment_subset hx
      (mem_closedBall_self (pow_nonneg hp.le _))
    exact fun z hz => h z (hu hz)
  exact hd.move he
theorem Sample.correct (hs : Sample D L f g) :
    (double D L).Negligible (fun p => f p.1 (moved D q p) - g p.2) :=
  ((hs.slopes.move hq).add hs.error).congr (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)
theorem Sample.lim (hs : Sample D L f g) {b : E} (hg : Tendsto g D.slices (𝓝 b)) :
    ∀ᶠ n in atTop, Tendsto (fun t => f n (moved D q (n,t))) D.slices (𝓝 b) := by
  filter_upwards [fixed_zero (hs.correct hq)] with n hn
  simpa only [Box.slices,sub_add_cancel,zero_add] using hn.add hg
variable {u : ℕ → D.Scalar} {v w : ℕ × D.Y → ℝ}
theorem Sample.divided (hs : Sample D L u v) (hw : (sliced D L).Visible w) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 D.b, Tendsto (fun t => (u n (moved D q (n,t))-v t) / w t^k)
      (atTop ×ˢ 𝓝 y) (𝓝 0) :=
  nearby_zero ((hs.correct hq).div ((hw.pow k).pull (anchors D.slices)))
theorem Sample.relative (hs : Sample D L u w) (hw : (sliced D L).Visible w) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 D.b, Tendsto (fun t => u n (moved D q (n,t)) / w t)
      (atTop ×ˢ 𝓝 y) (𝓝 1) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hw.nonzero
  filter_upwards [hs.divided hq hw 1] with n hn
  filter_upwards [hn,eventually_eventually_nhds.mpr hV] with y hy hv
  have ht := hy.add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_fst.eventually hU,tendsto_snd.eventually hv] with t hu hv
  have hn : w t ≠ 0 := h ⟨hu,hv⟩
  rw [pow_one,sub_div,div_self hn,sub_add_cancel]
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Slices
section -- module Hilbert16.Reexpansion.Range
noncomputable section
open Filter Function Set Metric Topology
namespace Hilbert16.Reexpansion
open Elimination Box Box.Axis
variable {D : Box} {L : HitFloor} {q : ℕ × ℕ → D.X × D.Y}
theorem Sample.weighted {u f : ℕ → D.Scalar} {v w : ℕ × D.Y → ℝ} {c : ℝ} {k : ℕ}
    (hs : Sample D L u v) (hf : Sample D L f w) (hw : (sliced D L).Visible w)
    (hq : (lifts L).Negligible (fun p => q p - D.atHit p.2))
    (ht : Tendsto (fun t => v t / w t ^ k) D.slices (𝓝 c)) :
    ∀ᶠ n in atTop, Tendsto (fun t => u n (moved D q (n,t)) / f n (moved D q (n,t)) ^ k)
      D.slices (𝓝 c) := by
  filter_upwards [hs.divided hq hw k,hf.relative hq hw] with n hn hr
  have h₁ := hn.self_of_nhds.add ht
  have h₂ := hr.self_of_nhds.pow k
  rw [one_pow] at h₂
  have h₃ := h₁.div h₂ one_ne_zero
  rw [zero_add,div_one] at h₃
  refine h₃.congr' ?_
  filter_upwards [hw.nonzero] with t hu
  dsimp
  rw [← add_div,sub_add_cancel,div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hu)]
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
namespace Family
variable (T : Family C D)
public def parameter := fun n y => (T.forward n y).1.2
public def height := fun n y => (T.forward n y).2
public def mass := fun n y => C.H (T.forward n y).1
public def numerator := fun n y => F (A.put (C.chart.restore (T.forward n y)))
/-- Independence is required only on a power neighbourhood
in the free variables, but an ordinary neighbourhood of
fixed radius for the chosen depth. -/
public def Independent : Prop :=
  ∃ N : ℕ, ∃ φ : ℕ → D.X → B.X, ∀ᶠ p in depths D.slices,
    ∀ x ∈ closedBall (D.x p.2.1) (T.floor.r p.2.1 ^ N), (T.forward p.1 (x,p.2.2)).1.1 = φ p.1 x
variable {T} {n : ℕ} {H : Correction D} {R : Calibrated C H.box}
theorem Matches.point (h : T.Matches n q H R) (t : ℕ × D.Y) : H.box.slice t = moved D q (n,t) := by
  change ((H.q t.1).1,t.2) = ((q (n,t.1)).1,t.2)
  rw [h.1]
theorem Matches.input (h : T.Matches n q H R) (t : ℕ × D.Y) :
    R.inputs t = T.forward n (moved D q (n,t)) := by
  rw [Calibrated.inputs,comp_apply,h.point,h.2.2.1]
theorem Independent.fixed (h : T.Independent) (hq : T.L.Negligible (fun p => q p - T.init p)) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      ∀ᶠ t in D.slices, (R.inputs t).1.1 = B.x (R.σ t.1) := by
  obtain ⟨N,φ,hi⟩ := h
  have he := hi.and (free_shift hq N)
  filter_upwards [(at_depth D.slices).mp he] with n hn H R h
  have hh : ∀ᶠ t in D.slices, (R.inputs t).1.1 = φ n (H.q t.1).1 := by
    filter_upwards [hn] with t ht
    rw [h.input,h.1]
    exact ht.1 _ (by rw [mem_closedBall,dist_eq_norm]; exact ht.2)
  have ha := (tendsto_id.prodMk H.ordinary).eventually hh
  have ho : ∀ᶠ i in atTop, φ n (H.q i).1 = B.x (R.σ i) := by
    filter_upwards [ha,R.hit] with i ha hi
    exact ha.symm.trans (congrArg (fun v => v.1.1) hi)
  exact (hh.and (tendsto_fst.eventually ho)).mono fun _ ht => ht.1.trans ht.2
end Family
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.Range
section -- module Hilbert16.Reexpansion.TrialLimits
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.Family
open Elimination Box Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (T : Family C D) (r : ℕ × D.Y → ℝ) (c : ℝ)
public structure Trials : Prop where
  dim : D.dim ≤ B.dim
  fixed : T.Independent
  param : ∃ p, Sample D T.floor T.parameter p ∧ Tendsto p D.slices (𝓝 A.b)
  w : ∃ w, Sample D T.floor T.height w ∧ Tendsto w D.slices (𝓝 0)
  size : Sample D T.floor T.width r
  visible : (sliced D T.floor).Visible r
  zero : Tendsto r D.slices (𝓝 0)
  centre : ∃ h, Sample D T.floor T.mass h ∧
    Tendsto (fun t => h t / r t^(2*m.factorial)) D.slices (𝓝 c)
variable {T r c} {n : ℕ} {q : ℕ × ℕ → D.X × D.Y} {H : Correction D}
  {R : Calibrated C H.box}
public structure Numerical (R : Calibrated C H.box) (c : ℝ) : Prop where
  range : R.Range
  small : Tendsto (R.width ∘ H.box.slice) D.slices (𝓝 0)
  mass : Tendsto (fun t => C.H (R.inputs t).1 / R.width (H.box.slice t)^(2*m.factorial))
    D.slices (𝓝 c)
theorem Numerical.hits (k : Numerical R c) :
    Tendsto (fun i => C.H (A.rest.atHit (R.σ i)) / R.width (H.box.atHit i)^(2*m.factorial))
      atTop (𝓝 c) := by
  refine (k.mass.comp (tendsto_id.prodMk H.box.hy)).congr' ?_
  filter_upwards [R.hit] with i hi
  change C.H (R.forward (H.box.atHit i)).1 / _ = _
  rw [hi]
  rfl
theorem Trials.numerical (h : T.Trials r c) (hq : T.L.Negligible (fun p => q p - T.init p)) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      Numerical R c := by
  obtain ⟨p,hp,hp'⟩ := h.param
  obtain ⟨w,hw,hw'⟩ := h.w
  obtain ⟨s,hs,hs'⟩ := h.centre
  filter_upwards [h.fixed.fixed hq,hp.lim hq hp',hw.lim hq hw',h.size.lim hq h.zero,
    hs.weighted h.size h.visible hq hs'] with n hf hp hw hz hm H R he
  have hb : H.box.slices = D.slices := rfl
  constructor
  · refine ⟨h.dim,hf H R he,?_,?_⟩
    · simp only [he.input,hb]
      exact hp
    · simp only [he.input,hb]
      exact hw
  · simp only [comp_def,he.2.2.2,he.point]
    exact hz
  · simp only [he.input,he.2.2.2,he.point]
    exact hm
theorem Trials.transverse {v : ℝ} {w : ℕ × D.Y → ℝ} (h : T.Trials r c)
    (hq : T.L.Negligible (fun p => q p - T.init p))
    (hs : Sample D T.floor T.height w) (hw : Tendsto (fun t => w t / r t) D.slices (𝓝 v)) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      Tendsto (fun t => (R.inputs t).2 / R.width (H.box.slice t)) D.slices (𝓝 v) := by
  have ht := hs.weighted h.size h.visible hq (k := 1) (by simpa only [pow_one] using hw)
  filter_upwards [ht] with n ht H R he
  simp only [he.input,he.2.2.2,he.point]
  simpa only [pow_one,height] using ht
public abbrev rebase (E : D.Axis) (H : Correction D) : H.box.Axis := ⟨E.E,E.e,E.origin⟩
public def before {E : D.Axis} (W : SectionWidth C E) (H : Correction D) : SectionWidth C (rebase E H) :=
  ⟨W.param,W.width,W.lower,W.upper,W.positive,W.large,W.small,W.mass⟩
theorem Trials.bounded {E : D.Axis} {W : SectionWidth C E} (h : T.Trials W.size c)
    (hq : T.L.Negligible (fun p => q p - T.init p)) (hn : Sample D T.floor T.numerator W.numerator) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      (before W H).Accurate R := by
  filter_upwards [h.size.relative hq h.visible,hn.divided hq h.visible m] with n hr he H R hc
  constructor
  · simp only [hc.2.2.2,hc.point]
    exact hr
  · simp only [Calibrated.project,comp_apply,hc.2.2.1,hc.point]
    exact he
end Hilbert16.Reexpansion.Family
end
end -- module Hilbert16.Reexpansion.TrialLimits
section -- module Hilbert16.Reexpansion.Stages
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.Family
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {D : Box} {H : Correction D} {R : Calibrated S.C H.box} {c : ℝ} {L : HitFloor}
theorem Numerical.size (h : Numerical R c) :
    Tendsto (R.width ∘ H.box.atHit) atTop (𝓝 0) := h.small.comp (tendsto_id.prodMk H.box.hy)
theorem Numerical.mass_cost (h : Numerical R c) (hv : L.Visible S.mass) :
    (L.pull R.inc.tendsto_atTop).Visible (R.width ∘ H.box.atHit) := by
  have hu : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.width (H.box.atHit i)^(2*m.factorial)) := by
    refine (hv.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit h.hits) ?_
    filter_upwards [R.unit] with i hi
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hi.self_of_nhds)).symm
  exact hu.of_pow (by positivity) h.size
theorem Numerical.field_cost {v : ℝ} (h : Numerical R c) (hv : L.Visible (B.values F))
    (ht : Tendsto (R.field ∘ H.box.atHit) atTop (𝓝 v)) :
    (L.pull R.inc.tendsto_atTop).Visible (R.width ∘ H.box.atHit) := by
  have hu : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.width (H.box.atHit i)^m) := by
    refine (hv.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit ht) ?_
    exact R.atHits.mono fun _ hi => hi.trans (mul_comm _ _)
  exact hu.of_pow (by have := S.C.order; omega) h.size
public abbrev output {k} (W : Scales H.box k) : Chart := ⟨H.box,k,W⟩
variable (T : Family S.C D) (P : Language) (Z : (Q : Chart) → Q.Scalar → Prop)
public def Encodes : Prop :=
  ∀ q, T.L.Negligible (fun p => q p - T.init p) → ∀ᶠ n in atTop,
    ∀ (H : Correction D) (R : Calibrated S.C H.box), T.Matches n q H R → ∀ h : R.Range,
      ∃ (k : ℕ) (W : Scales H.box k), (output W).Monomial R.width ∧ B.Compatible (output W) h.change ∧
        Z (output W) R.field ∧ ∀ L : HitFloor, (L.pull R.inc.tendsto_atTop).Visible (R.width ∘ H.box.atHit) →
          P.records.holds B (output W) h.change L
variable {T P}
set_option maxHeartbeats 700000 in
theorem promotion {r w : ℕ × D.Y → ℝ} {v : ℝ}
    (h : T.Bounds) (htr : T.Trials r 0) (ht : Sample D T.floor T.height w)
    (hw : Tendsto (fun t => w t / r t) D.slices (𝓝 v)) (hv : v ≠ 0)
    (he : T.Encodes P (fun _ _ => True)) : Nonempty (P.Promotion S) := by
  obtain ⟨q,hq,hc⟩ := h.correct
  obtain ⟨n,⟨H,R,hR⟩,ha,hw,he⟩ := (hc.and ((htr.numerical hq).and
    ((htr.transverse hq ht hw).and (he q hq)))).exists
  have a := ha H R hR
  have h₁ := hw H R hR
  obtain ⟨k,W,hm,hr,_,hb⟩ := he H R hR a.range
  obtain ⟨b,_,hu⟩ := Calibrated.stable_dominant a.range hv h₁ a.mass
  have hu' : Tendsto (R.field ∘ H.box.atHit) atTop (𝓝 b) := hu.comp (tendsto_id.prodMk H.box.hy)
  exact ⟨⟨output W,R,a.range,⟨hr,fun L hL => hb L (a.field_cost hL hu')⟩,hm,v,hv,h₁,a.mass⟩⟩
theorem rescaling {E : D.Axis} {U : SectionWidth S.C E}
    (h : T.Bounds) (htr : T.Trials U.size c) (hc : 0 < c) (hu : Sample D T.floor T.numerator U.numerator)
    (he : T.Encodes P (fun Q f => Q.W.Differentiated f ∧ P.normal Q f)) :
    Nonempty (P.Rescaling S) := by
  obtain ⟨q,hq,ho⟩ := h.correct
  obtain ⟨n,⟨H,R,hR⟩,ha,ht,he⟩ := (ho.and ((htr.numerical hq).and
    ((htr.bounded hq hu).and (he q hq)))).exists
  have a := ha H R hR
  have ht' := ht H R hR
  obtain ⟨k,W,hm,hr,⟨hd,hn⟩,hb⟩ := he H R hR a.range
  obtain ⟨g,hg,_⟩ := hd.bounded ht'.bounded
  have hv : Tendsto (R.field ∘ H.box.atHit) atTop (𝓝 (g D.b)) := hg.self_of_nhds.comp H.box.hits
  exact ⟨⟨output W,R,a.range,rebase E H,ht'.reference,ht'.bounded,hd,hn,hr,fun L hL => hb L (a.mass_cost hL),
    hm,a.size,⟨c,hc,a.hits⟩,fun L hL => hb L (a.field_cost hL hv)⟩⟩
end Hilbert16.Reexpansion.Family
end
end -- module Hilbert16.Reexpansion.Stages
section -- module Hilbert16.Reexpansion.External
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination Box
public abbrev external (B : Box) (L : HitFloor) : Box where
  X := B.X × ℝ
  Y := B.Y
  free := B.free ×ˢ 𝓝 0
  x := fun i => (B.x i,L.r i)
  y := B.y
  b := B.b
  hx := B.hx.prodMk L.zero
  hy := B.hy
namespace External
variable (B : Box)
public def input (z : (B.X × ℝ) × B.Y) := (z.1.1,z.2)
public def width (z : (B.X × ℝ) × B.Y) := z.1.2
public def pair (z : B.X × B.Y) (r : ℝ) := ((z.1,r),z.2)
@[simp] theorem first (z) (r) : input B (pair B z r) = z := rfl
@[simp] theorem second (z) (r) : width B (pair B z r) = r := rfl
@[simp] theorem both (z) : pair B (input B z) (width B z) = z := rfl
theorem input_cont : Continuous (input B) := (continuous_fst.comp continuous_fst).prodMk continuous_snd
variable {B} {D E : Box} {F : B.Scalar} {L : HitFloor}
theorem large (R : (external B L).Change D) :
    Tendsto (input B ∘ R.map ∘ D.slice) D.slices B.ranges :=
  ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd).comp R.large
theorem size (R : (external B L).Change D) :
    ∀ᶠ t in D.slices, width B (R.map (D.slice t)) = L.r (R.σ t.1) :=
  R.fixed.mono fun _ h => congrArg Prod.snd h
public def carry (R : B.Change D) (L : HitFloor) :
    (external B L).Change (external D (L.pull R.inc.tendsto_atTop)) where
  σ := R.σ
  inc := R.inc
  dim := R.dim
  map := fun z => pair B (R.map (input D z)) (width D z)
  hit := R.hit.mono fun i hi => congrArg (fun z => pair B z (L.r (R.σ i))) hi
  cont := by
    filter_upwards [R.cont] with i hi
    have h₁ : ContinuousAt (R.map ∘ input D) (pair D (D.atHit i) (L.r (R.σ i))) :=
      hi.comp (f := input D) (x := pair D (D.atHit i) (L.r (R.σ i))) (input_cont D).continuousAt
    exact (h₁.fst.prodMk (continuousAt_fst.snd)).prodMk h₁.snd
  unique := by
    filter_upwards [R.unique] with i hi
    let p := pair D (D.atHit i) (L.r (R.σ i))
    filter_upwards [((input_cont D).tendsto p).eventually hi] with z hz he
    have hu := hz (congrArg (input B) he)
    have hw : width D z = width D p := congrArg (width B) he
    exact (both D z).symm.trans (congrArg₂ (pair D) hu hw)
  fixed := R.fixed.mono fun _ hi => Prod.ext hi rfl
  ordinary := R.ordinary
/-- A tolerance on a whole slice of independent ordinary
inputs. The change still hits exactly and is locally unique. -/
public def Fitted (R : (external B L).Change D) (F : B.Scalar) (k : ℕ) : Prop :=
  Tendsto (fun t => F (input B (R.map (D.slice t))) / L.r (R.σ t.1)^k) D.slices (𝓝 0)
public def Squeeze (B : Box) (F : B.Scalar) (L : HitFloor) : Prop :=
  ∀ k, ∃ (D : Box) (R : (external B L).Change D), Fitted R F k
theorem Squeeze.carry (R : B.Change D) (h : Squeeze D (F ∘ R.map) (L.pull R.inc.tendsto_atTop)) :
    Squeeze B F L := by
  intro k
  obtain ⟨E,T,he⟩ := h k
  exact ⟨E,(External.carry R L).compose T,he⟩
theorem Squeeze.factor {G M : B.Scalar} {c : ℝ} (h : Squeeze B G L)
    (he : ∀ᶠ t in B.slices, F (B.slice t) = M (B.slice t) * G (B.slice t))
    (hm : Tendsto (M ∘ B.slice) B.slices (𝓝 c)) : Squeeze B F L := by
  intro k
  obtain ⟨D,T,ht⟩ := h k
  refine ⟨D,T,?_⟩
  have hd := (hm.comp T.approach).mul ht
  rw [mul_zero] at hd
  refine hd.congr' ?_
  filter_upwards [T.approach.eventually he,T.onSlice] with t he hq
  have hv : input B (T.map (D.slice t)) = B.slice (T.inputs t) := congrArg (input B) hq
  dsimp only [comp_apply]
  rw [hv,he,mul_div_assoc]
end External
end Hilbert16.Reexpansion
end
end -- module Hilbert16.Reexpansion.External
section -- module Hilbert16.Reexpansion.TransverseInput
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B D : Box} {A : B.Axis} {L : HitFloor}
public structure Coarse (A : B.Axis) (L : HitFloor) (D : Box) where
  K : (B.X × A.E) × ℝ → ℝ
  C : Coordinate A.rest.ranges K A.t
  R : (external A.rest L).Change D
  j : ℕ
  small : L.Negligible (fun i => K (A.rest.atHit i,A.z i))
namespace Coarse
variable (V : Coarse A L D)
public def w (i) := V.K (A.rest.atHit i,A.z i)
public def residual (i) := V.w (V.R.σ i) / L.r (V.R.σ i)^V.j
theorem lim : Tendsto V.residual atTop (𝓝 0) :=
  (V.small.div (L.visible_r.pow V.j)).zero.comp V.R.inc.tendsto_atTop
public abbrev box : Box where
  X := D.X
  Y := D.Y × ℝ
  free := D.free
  x := D.x
  y := fun i => (D.y i,V.residual i)
  b := (D.b,0)
  hx := D.hx
  hy := D.hy.prodMk_nhds V.lim
public abbrev floor := sliced V.box (L.pull V.R.inc.tendsto_atTop)
public def param (u : V.box.X × V.box.Y) := (u.1,u.2.1)
public def datum := V.R.map ∘ V.param
public def scale := width A.rest ∘ V.datum
public def point (u : V.box.X × V.box.Y) := (input A.rest (V.datum u),V.scale u ^ V.j * u.2.2)
public def map (u : V.box.X × V.box.Y) := pair B (A.put (V.C.restore (V.point u))) (V.scale u)
theorem lower : Tendsto (fun t : ℕ × V.box.Y => (t.1,t.2.1)) V.box.slices D.slices :=
  tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
theorem scale_eq : scale V ∘ V.box.slice =ᶠ[V.box.slices] V.floor.r :=
  V.lower.eventually (size V.R)
theorem param_limit : Tendsto (fun t => (V.point (V.box.slice t)).1) V.box.slices A.rest.ranges :=
  (large V.R).comp V.lower
theorem u_limit : Tendsto (fun t : ℕ × V.box.Y => t.2.2) V.box.slices (𝓝 0) :=
  (continuous_snd.tendsto V.box.b).comp tendsto_snd
theorem transverse : Tendsto (fun t => (V.point (V.box.slice t)).2) V.box.slices (𝓝 0) := by
  have h := ((V.floor.zero.congr' V.scale_eq.symm).pow V.j).mul V.u_limit
  rw [mul_zero] at h
  exact h
theorem point_limit : Tendsto (V.point ∘ V.box.slice) V.box.slices (A.rest.ranges ×ˢ 𝓝 0) :=
  V.param_limit.prodMk V.transverse
theorem height_ratio : Tendsto (fun t => (V.point (V.box.slice t)).2 / V.floor.r t ^ V.j)
    V.box.slices (𝓝 0) := by
  refine V.u_limit.congr' ?_
  filter_upwards [V.scale_eq,V.floor.pos] with t he hp
  change _ = (V.scale (V.box.slice t)^V.j * t.2.2) / V.floor.r t ^ V.j
  rw [show V.scale (V.box.slice t) = _ from he,mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
theorem hits : ∀ᶠ i in atTop, V.point (V.box.atHit i) = (A.rest.atHit (V.R.σ i),V.w (V.R.σ i)) ∧
    V.scale (V.box.atHit i) = L.r (V.R.σ i) := by
  filter_upwards [V.R.hit,V.R.inc.tendsto_atTop.eventually L.pos] with i he hp
  have hs : V.scale (V.box.atHit i) = L.r (V.R.σ i) := congrArg (width A.rest) he
  refine ⟨Prod.ext (congrArg (input A.rest) he) ?_,hs⟩
  change V.scale (V.box.atHit i)^V.j * V.residual i = _
  rw [hs,residual,mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
theorem anchor : ∀ᶠ i in atTop, V.point (V.box.atHit i) ∈ V.C.U ∧
    V.map (V.box.atHit i) = (external B L).atHit (V.R.σ i) := by
  have ha := V.C.anchor A.rest.hits A.z_limit V.small.zero
  filter_upwards [V.hits,V.R.inc.tendsto_atTop.eventually ha] with i hi ha
  rw [hi.1]
  refine ⟨ha.1,?_⟩
  rw [map,hi.1,hi.2,w,ha.2]
  exact Prod.ext rfl (A.read_coords _)
end Coarse
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.TransverseInput
section -- module Hilbert16.Reexpansion.Coarse
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External.Coarse
open Elimination Box
variable {B D : Box} {A : B.Axis} {L : HitFloor} (V : Coarse A L D)
theorem continuous_param : Continuous V.param := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
theorem cont : ∀ᶠ i in atTop, ContinuousAt V.point (V.box.atHit i) ∧ ContinuousAt V.scale (V.box.atHit i) := by
  filter_upwards [V.R.cont] with i hi
  have hd : ContinuousAt V.datum (V.box.atHit i) :=
    hi.comp (f := V.param) (x := V.box.atHit i) V.continuous_param.continuousAt
  have hs : ContinuousAt V.scale (V.box.atHit i) := hd.fst.snd
  exact ⟨((input_cont A.rest).continuousAt.comp hd).prodMk
    ((hs.pow V.j).mul continuousAt_snd.snd),hs⟩
theorem unique : ∀ᶠ i in atTop, ∀ᶠ q in 𝓝 (V.box.atHit i), V.map q = V.map (V.box.atHit i) → q = V.box.atHit i := by
  filter_upwards [V.anchor,V.hits,V.cont,V.R.unique,V.R.inc.tendsto_atTop.eventually L.pos] with i ha hh hc hu hp
  let y := V.box.atHit i
  filter_upwards [hc.1.eventually (V.C.box.openSet.eventually_mem ha.1),
    (V.continuous_param.tendsto y).eventually hu] with q hq hu he
  have hw : V.scale q = V.scale y := congrArg (width B) he
  have he' : V.point q = V.point y := V.C.injOn hq ha.1 (A.injective (congrArg (input B) he))
  have h₁ : input A.rest (V.datum q) = input A.rest (V.datum y) := congrArg Prod.fst he'
  have h₂ : V.datum q = V.datum y :=
    (both _ _).symm.trans ((congrArg₂ (pair A.rest) h₁ hw).trans (both _ _))
  have h₃ : V.param q = V.param y := hu h₂
  have h₄ : V.scale q ^ V.j * q.2.2 = V.scale y ^ V.j * y.2.2 := congrArg Prod.snd he'
  rw [hw,show V.scale y = _ from hh.2] at h₄
  obtain ⟨h₅,h₆⟩ := Prod.mk.inj h₃
  exact Prod.ext h₅ (Prod.ext h₆ (mul_left_cancel₀ (pow_ne_zero _ hp.ne') h₄))
public def change : (external B L).Change V.box where
  σ := V.R.σ
  inc := V.R.inc
  dim := by
    change Module.finrank ℝ (D.Y × ℝ) ≤ B.dim
    rw [Module.finrank_prod,Module.finrank_self,← A.dim]
    exact Nat.add_le_add_right V.R.dim 1
  map := V.map
  hit := V.anchor.mono fun _ hi => hi.2
  cont := by
    filter_upwards [V.cont,V.anchor] with i hi ha
    have he := (A.analytic _).continuousAt.comp ((V.C.analytic _ ha.1).continuousAt.comp hi.1)
    exact (he.fst.prodMk hi.2).prodMk he.snd
  unique := V.unique
  fixed := V.lower.eventually V.R.fixed
  ordinary := by
    have h₁ := V.C.limit.comp V.point_limit
    have h₂ := A.put_limit.comp (V.param_limit.prodMk h₁)
    have h₃ := tendsto_snd.comp h₂
    exact h₃
theorem fits_simple {F : B.Scalar} (hf : V.K = A.field F) : Fitted V.change F V.j := by
  refine V.height_ratio.congr' ?_
  filter_upwards [V.point_limit.eventually V.C.large] with t ht
  have he : V.K (V.C.restore (V.point (V.box.slice t))) = (V.point (V.box.slice t)).2 :=
    V.C.apply_restore ht
  rw [← he]
  exact congrArg (fun K => K (V.C.restore (V.point (V.box.slice t))) / V.floor.r t^V.j) hf
end Hilbert16.Reexpansion.External.Coarse
end
end -- module Hilbert16.Reexpansion.Coarse
section -- module Hilbert16.Reexpansion.Squeezing
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {L : HitFloor} {m : ℕ}
theorem Squeeze.simple (C : A.Simple F) (h : L.Negligible (F ∘ B.atHit)) : Squeeze B F L := by
  have hh : L.Negligible (fun i => A.field F (A.rest.atHit i,A.z i)) :=
    h.congr (Eventually.of_forall fun _ => congrArg F (Prod.ext rfl (A.read_coords _).symm))
  intro k
  let V : Coarse A L (external A.rest L) := ⟨A.field F,C,Change.same _,k,hh⟩
  exact ⟨V.box,V.change,V.fits_simple rfl⟩
variable (C : A.Contacts F m) (R : (external A.rest L).Change D)
  (hw : L.Negligible (A.w F m)) (k : ℕ)
public def spread : Coarse A L D := ⟨vertical (A.field F) (m-1),C.chart,R,k+1,hw⟩
set_option maxHeartbeats 800000 in
theorem spread_fits (h : Fitted R C.H (k*(2*m.factorial)+1)) :
    Fitted (spread C R hw k).change F k := by
  let V := spread C R hw k
  let P := C.along V.param_limit (C.chart.limit.comp V.point_limit)
  have he : P.w =ᶠ[V.box.slices] fun t => (V.point (V.box.slice t)).2 := by
    filter_upwards [V.point_limit.eventually C.chart.large] with t ht
    exact C.chart.apply_restore ht
  have h₁ : V.floor.Within (k+1) P.w := by
    apply Floor.within_of_ratio (u := 0)
    exact V.height_ratio.congr' (he.symm.mono fun t ht => congrArg (· / V.floor.r t ^ V.j) ht)
  have h₂ : V.floor.Within (k*(2*m.factorial)+1) P.H := by
    apply Floor.within_of_ratio (u := 0)
    unfold Fitted at h
    have hh := h.comp V.lower
    refine hh.congr' (Eventually.of_forall fun t => ?_)
    rfl
  have ht := P.coarse (L := V.floor) (J := k+1) (M := k) (lt_add_one k) h₁ h₂
  exact ht
variable {C R hw k}
theorem Squeeze.coarse (hw : L.Negligible (A.w F m)) (hh : Squeeze A.rest C.H L) : Squeeze B F L := by
  intro k
  obtain ⟨D,R,hR⟩ := hh (k*(2*m.factorial)+1)
  exact ⟨_,_,spread_fits C R hw k hR⟩
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.Squeezing
section -- module Hilbert16.Reexpansion.ZeroSlices
noncomputable section
open Filter Function Metric Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
public def Spreads (B : Box) (F : B.Scalar) : Prop :=
  ∀ᶠ t in B.slices, (F =ᶠ[𝓝 (B.atHit t.1)] 0) → F (B.slice t) = 0
variable {B : Box} {F : B.Scalar} {L : HitFloor}
theorem spreads (ha : ∀ᶠ q in B.ranges, AnalyticAt ℝ F q) : Spreads B F := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp ha
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  have ht := ball_mem_nhds B.b hr
  filter_upwards [tendsto_fst.eventually (B.hx.eventually hU),tendsto_fst.eventually (B.hy.eventually ht),
    tendsto_snd.eventually ht] with t hx hy hz he
  let g := fun y => F (B.x t.1,y)
  have hf : AnalyticOnNhd ℝ g (ball B.b r) := by
    intro y hy
    have hs : AnalyticAt ℝ F (B.x t.1,y) := h ⟨hx,hb hy⟩
    exact hs.comp (analyticAt_const.prod analyticAt_id)
  have hu : g =ᶠ[𝓝 (B.y t.1)] (fun _ => (0:ℝ)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  exact hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball _ _).isPreconnected hy hu hz
theorem Spreads.sub (h : Spreads B F) {σ : ℕ → ℕ} (hs : StrictMono σ) : Spreads (B.sub σ hs) F :=
  (Change.subseq B σ hs).approach.eventually h
theorem Spreads.normalize (h : Spreads B F) {n : ℕ} (W : Scales B n) (a : Flags.Exponent n) :
    Spreads B (W.normalize a F) := by
  filter_upwards [h] with t ht he
  have hz : F (B.slice t) = 0 := ht (he.mono fun q hq =>
    (div_eq_zero_iff.mp hq).resolve_right (W.pos a q).ne')
  simp [Scales.normalize,hz]
theorem Squeeze.identity (h : B.Identical F) (hs : Spreads B F) : Squeeze B F L := by
  intro k
  refine ⟨external B L,Change.same _,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hs,tendsto_fst.eventually h] with t hs he
  change 0 = F (B.slice t) / L.r t.1^k
  rw [hs he,zero_div]
variable {A : B.Axis} {m : ℕ} (C : A.Contacts F m)
theorem analytic_mass : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ C.H p := by
  have ht : Tendsto (fun p => (p,(0:ℝ))) A.rest.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [ht.eventually C.chart.large,(tendsto_id.prodMk C.base_limit).eventually C.analytic]
    with p hp ha
  have hu : AnalyticAt ℝ (fun p => (p,C.base p)) p :=
    (C.chart.analytic _ hp).comp (f := fun p => (p,(0:ℝ))) (analyticAt_id.prod analyticAt_const)
  exact Finset.analyticAt_fun_sum (Finset.range (m-1)) fun j _ =>
    ((analytic_vertical ha j).comp (f := fun p => (p,C.base p)) hu).pow (Elimination.power m j)
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.ZeroSlices
section -- module Hilbert16.Reexpansion.SmallFactors
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B : Chart} {F : B.Scalar} {a : Flags.Exponent B.n} {L : HitFloor}
theorem slice_small (hm : B.Monomial F) (hz : Tendsto (B.values F) atTop (𝓝 0)) :
    Tendsto (F ∘ B.box.slice) B.box.slices (𝓝 0) := by
  obtain ⟨a,c,hc,h⟩ := hm
  have ht : Tendsto (B.values (B.W.normalize a F)) atTop (𝓝 c) :=
    h.comp (tendsto_id.prodMk B.box.hy)
  have hp : 0 < a := by
    rcases lt_trichotomy a 0 with hn | rfl | hp
    · have he := hz.mul (tendsto_inv_atTop_zero.comp ((B.W.large hn B.box.b).comp B.box.hits))
      rw [zero_mul] at he
      have he' : Tendsto (B.values (B.W.normalize a F)) atTop (𝓝 0) := by
        simpa only [Chart.values,Scales.normalize,comp_def,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv] using he
      exact (hc (tendsto_nhds_unique ht he')).elim
    · rw [Scales.normalize_zero] at ht
      exact (hc (tendsto_nhds_unique ht hz)).elim
    exact hp
  have he := ((B.W.small hp B.box.b).comp (B.box.slice_limit B.box.b)).mul h
  rw [zero_mul] at he
  exact he.congr' (Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne')
theorem Squeeze.divide (h : Squeeze B.box (B.W.normalize a F) L) (ha : 0 ≤ a) :
    Squeeze B.box F L := by
  rcases ha.eq_or_lt with he | hp
  · rwa [← he,Scales.normalize_zero] at h
  apply h.factor (M := B.W.monomial a) _ ((B.W.small hp _).comp (B.box.slice_limit _))
  exact Eventually.of_forall fun _ => (mul_div_cancel₀ _ (B.W.pos _ _).ne').symm
theorem Squeeze.small (H : B.W.First F)
    (h : (sliced B.box L).Negligible (B.W.monomial H.order ∘ B.box.slice)) :
    Squeeze B.box F L := by
  intro k
  have ht := H.limit.self_of_nhds.comp (B.box.slice_limit B.box.b)
  have he := (h.div ((sliced B.box L).visible_r.pow k)).zero.mul ht
  rw [zero_mul] at he
  refine ⟨external B.box L,Change.same _,he.congr' (Eventually.of_forall fun t => ?_)⟩
  change B.W.monomial H.order (B.box.slice t) / L.r t.1^k *
    (F (B.box.slice t) / B.W.monomial H.order (B.box.slice t)) = F (B.box.slice t) / L.r t.1^k
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (B.W.pos _ _).ne']
variable {P : Language} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
theorem Squeeze.rescale (T : P.Rescaling S) (h : Squeeze T.D.box T.R.field (T.next L)) :
    Squeeze B.box F L := by
  apply Squeeze.carry T.range.change
  have hz := (slice_small T.monomial T.small).pow m
  exact h.factor (M := T.R.width^m) ((Box.Axis.Calibrated.factor T.monomial).symm) hz
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.SmallFactors
section -- module Hilbert16.Reexpansion.SkeletonExit
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B : Chart} {F : B.Scalar} {a : Flags.Exponent B.n} {L : HitFloor} {P : Language}
theorem small_charge (hm : L.Negligible (B.values (B.W.monomial a)))
    (hc : ∃ p : ℕ, 0 < p ∧ ∀ᶠ t in B.box.slices,
      B.W.charge a (B.box.atHit t.1) ≤ (p:ℝ)*B.W.charge a (B.box.slice t)) :
    (sliced B.box L).Negligible (B.W.monomial a ∘ B.box.slice) := by
  obtain ⟨p,hp,hc⟩ := hc
  intro k
  filter_upwards [hc,tendsto_fst.eventually (hm (k*p)),tendsto_fst.eventually L.pos] with t hc hm hr
  change |B.W.monomial a (B.box.slice t)| ≤ L.r t.1^k
  change |B.W.monomial a (B.box.atHit t.1)| ≤ L.r t.1^(k*p) at hm
  rw [abs_of_pos (B.W.pos _ _)]
  rw [abs_of_pos (B.W.pos _ _),pow_mul] at hm
  by_contra! h
  apply (pow_lt_pow_left₀ h (pow_nonneg hr.le _) hp.ne').not_ge
  refine le_trans ?_ hm
  unfold Scales.monomial
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg]
  exact neg_le_neg hc
public def SmallExit (P : Language) : Prop :=
  ∀ (B : Chart) (F : B.Scalar) (L : HitFloor) (H : B.W.First F),
    P.normal B (B.W.normalize H.order F) → L.Negligible (B.values (B.W.monomial H.order)) →
      (sliced B.box L).Negligible (B.W.monomial H.order ∘ B.box.slice)
theorem squeeze (hs : SmallExit P) (ht : P.Skeleton B F L) (ha : Spreads B.box F) : Squeeze B.box F L := by
  induction ht with
  | sub σ hs₁ _ ih => exact Squeeze.carry (Change.subseq _ σ hs₁) (ih (ha.sub hs₁))
  | identity he => exact Squeeze.identity he ha
  | small H hd hm => exact Squeeze.small H (hs _ _ _ H hd hm)
  | divide H ho _ _ ih => exact (ih (ha.normalize _ H.order)).divide ho
  | simple _ _ C hh => exact Squeeze.simple C hh
  | coarse S _ hw _ _ ih => exact Squeeze.coarse hw (ih (spreads (analytic_mass S.C)))
  | rescale S _ T _ _ ih => exact Squeeze.rescale T (ih (spreads T.expanded.analytic))
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.SkeletonExit
section -- module Hilbert16.Reexpansion.RawPromotion
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box Box.Axis
theorem signed (f : ℕ → ℝ) : ∃ (σ : ℕ → ℕ) (ε : ℝ), StrictMono σ ∧ ε ≠ 0 ∧
    ∀ᶠ i in atTop, f (σ i) = ε * |f (σ i)| := by
  by_cases h : ∀ᶠ i in atTop, 0 ≤ f i
  · exact ⟨id,1,strictMono_id,one_ne_zero,h.mono fun i hi => by simp [abs_of_nonneg hi]⟩
  obtain ⟨σ,hs,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  exact ⟨σ,-1,hs,by norm_num,Eventually.of_forall fun i => by simp [abs_of_neg (lt_of_not_ge (hh i))]⟩
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m} {L : HitFloor}
theorem Fitted.sub {R : (external B L).Change D} {k : ℕ} (he : Fitted R F k)
    (σ : ℕ → ℕ) (hs : StrictMono σ) : Fitted (R.compose (Change.subseq _ σ hs)) F k := by
  unfold Fitted at *
  exact he.comp (Change.subseq D σ hs).approach
public structure Dominant (C : A.Contacts F m) (L : HitFloor) (D : Box) where
  R : (external A.rest L).Change D
  ε : ℝ
  nz : ε ≠ 0
  sign : ∀ᶠ i in atTop, A.w F m (R.σ i) = ε * L.r (R.σ i)
  centre : Fitted R C.H (2*m.factorial)
namespace Dominant
variable (V : Dominant C L D)
public def scale := width A.rest ∘ V.R.map
public def point (u) := (input A.rest (V.R.map u),V.ε * V.scale u)
theorem size_eq : V.scale ∘ D.slice =ᶠ[D.slices] (sliced D (L.pull V.R.inc.tendsto_atTop)).r := size V.R
theorem continuous : ∀ᶠ i in atTop, ContinuousAt V.point (D.atHit i) ∧ ContinuousAt V.scale (D.atHit i) := by
  filter_upwards [V.R.cont] with i hi
  have hs : ContinuousAt V.scale (D.atHit i) := hi.fst.snd
  exact ⟨((input_cont _).continuousAt.comp hi).prodMk (continuousAt_const.mul hs),hs⟩
public def lift : Calibrated C D where
  σ := V.R.σ
  inc := V.R.inc
  forward := V.point
  width := V.scale
  hit := by
    filter_upwards [V.R.hit,V.sign] with i hi hs
    rw [hs,point,scale,comp_apply,hi]
    rfl
  continuous := V.continuous.mono fun _ hi => hi.1
  unit := by
    filter_upwards [V.continuous,V.R.hit,V.R.inc.tendsto_atTop.eventually L.pos] with i hc he hp
    have hi : V.scale (D.atHit i) ≠ 0 := by rw [scale,comp_apply,he]; exact hp.ne'
    exact hc.2.eventually_ne hi
  unique := by
    filter_upwards [V.R.unique] with i hi
    filter_upwards [hi] with u hu he
    apply hu
    have hp : input A.rest (V.R.map u) = input A.rest (V.R.map (D.atHit i)) := congrArg Prod.fst he
    have hw : V.scale u = V.scale (D.atHit i) := mul_left_cancel₀ V.nz (congrArg Prod.snd he)
    exact (both _ _).symm.trans ((congrArg₂ (pair A.rest) hp hw).trans (both _ _))
theorem range : V.lift.Range where
  dim := by have h : D.dim ≤ A.rest.dim := V.R.dim; have := A.dim; omega
  fixed := V.R.fixed.mono fun _ he => congrArg Prod.fst he
  param := V.R.ordinary
  height := by
    have h := ((sliced D (L.pull V.R.inc.tendsto_atTop)).zero.congr' V.size_eq.symm).const_mul V.ε
    rw [mul_zero] at h
    exact h
theorem transverse : Tendsto (fun q => (V.lift.inputs q).2 / V.lift.width (D.slice q)) D.slices (𝓝 V.ε) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [V.size_eq,(sliced D (L.pull V.R.inc.tendsto_atTop)).pos] with q he hp
  exact (mul_div_cancel_right₀ _ (he.trans_ne hp.ne')).symm
theorem mass : Tendsto (fun q => C.H (V.lift.inputs q).1 / V.lift.width (D.slice q)^(2*m.factorial))
    D.slices (𝓝 0) := by
  have h := V.centre
  unfold Fitted at h
  exact h.congr' (V.size_eq.mono fun t ht => congrArg (fun v => C.H (V.point (D.slice t)).1 / v^(2*m.factorial)) ht.symm)
theorem stable : D.Stable V.lift.field := Calibrated.stable_dominant V.range V.nz V.transverse V.mass
end Dominant
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.RawPromotion
section -- module Hilbert16.Reexpansion.ReferencePromotion
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {P : Language} {L : HitFloor} {hw : L.Visible S.w}
theorem dominant_of_squeeze (h : Squeeze A.rest S.C.H (S.floor hw)) :
    ∃ D : Box, Nonempty (Dominant S.C (S.floor hw) D) := by
  obtain ⟨D,R,hR⟩ := h (2*m.factorial)
  obtain ⟨σ,ε,hs,hn,he⟩ := signed (S.w ∘ R.σ)
  exact ⟨D.sub σ hs,⟨R.compose (Change.subseq D σ hs),ε,hn,he,hR.sub σ hs⟩⟩
theorem dominant_of_skeleton (hs : SmallExit P) (h : P.Skeleton S.lower S.C.H (S.floor hw)) :
    ∃ D : Box, Nonempty (Dominant S.C (S.floor hw) D) :=
  dominant_of_squeeze (squeeze hs h (spreads (analytic_mass S.C)))
theorem dominant_of_slices (h : Tendsto (fun t => S.C.H (A.rest.slice t) / (S.floor hw).r t.1^(2*m.factorial))
    A.rest.slices (𝓝 0)) :
    ∃ D : Box, Nonempty (Dominant S.C (S.floor hw) D) := by
  let E := external A.rest (S.floor hw)
  have hr : Fitted (Change.same E) S.C.H (2*m.factorial) := h
  obtain ⟨σ,ε,hs,hn,he⟩ := signed S.w
  exact ⟨E.sub σ hs,⟨(Change.same E).compose (Change.subseq E σ hs),ε,hn,he,hr.sub σ hs⟩⟩
/-- This exact product construction works when the reference
map itself belongs to the required analytic language. -/
theorem Dominant.promote {D : Chart} (V : Dominant S.C (S.floor hw) D.box)
    (he : P.records.Valid B D V.range.change F) (hm : D.Monomial V.scale) :
    Nonempty (P.Promotion S) :=
  ⟨D,V.lift,V.range,he,hm,V.ε,V.nz,V.transverse,V.mass⟩
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.ReferencePromotion
section -- module Hilbert16.Reexpansion.MonomialQuotient
noncomputable section
open Filter Function Topology
namespace Hilbert16.Elimination.Chart
variable {B : Chart} {f w : B.Scalar}
theorem Monomial.inv (h : B.Monomial f) : B.Monomial f⁻¹ := by
  obtain ⟨a,c,hc,ht⟩ := h
  refine ⟨-a,c⁻¹,inv_ne_zero hc,(ht.inv₀ hc).congr' (Eventually.of_forall fun t => ?_)⟩
  change (f (B.box.slice t) / B.W.monomial a (B.box.slice t))⁻¹ = _
  have he : B.W.monomial (-a) (B.box.slice t) = (B.W.monomial a (B.box.slice t))⁻¹ := by
    simp only [Scales.monomial,Scales.charge_neg,Pi.neg_apply,Real.exp_neg]
  change _ = (f (B.box.slice t))⁻¹ / B.W.monomial (-a) (B.box.slice t)
  rw [he,inv_div,inv_div_inv]
theorem Monomial.div (h : B.Monomial f) (hw : B.Monomial w) : B.Monomial (f/w) := by
  rw [div_eq_mul_inv]
  exact h.mul hw.inv
/-- Both functions need a monomial expansion on the *same*
chart, but their charges may change by an unbounded factor
on the ordinary slices. -/
theorem Monomial.small_ratio (h : B.Monomial f) (hw : B.Monomial w) (k : ℕ)
    (ht : Tendsto (fun i => f (B.box.atHit i) / w (B.box.atHit i)^k) atTop (𝓝 0)) :
    Tendsto (fun q => f (B.box.slice q) / w (B.box.slice q)^k) B.box.slices (𝓝 0) :=
  Reexpansion.External.slice_small (h.div (hw.pow k)) ht
end Hilbert16.Elimination.Chart
end
end -- module Hilbert16.Reexpansion.MonomialQuotient
section -- module Hilbert16.Reexpansion.Pending
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B D : Box} {L H : HitFloor}
public def atWidth (D : Box) (q : ℕ × D.Y) (w : ℝ) := pair D (D.slice q) w
public structure Plan (B : Box) (L : HitFloor) where
  D : Box
  H : HitFloor
  R : (external B L).Change (external D H)
  retain : ∀ z, width B (R.map z) = width D z
  fixed : ∀ᶠ p in D.slices ×ˢ 𝓝 0, (R.map (atWidth D p.1 p.2)).1.1 = B.x (R.σ p.1.1)
  ordinary : Tendsto (fun p => (R.map (atWidth D p.1 p.2)).2) (D.slices ×ˢ 𝓝 0) (𝓝 B.b)
namespace Plan
variable (U : Plan B L)
public abbrev value (q : ℕ × U.D.Y) (w : ℝ) := input B (U.R.map (atWidth U.D q w))
public abbrev indices (q : ℕ × U.D.Y) (w : ℝ) := (U.R.σ q.1,(U.value q w).2)
theorem widths : U.H.r =ᶠ[atTop] L.r ∘ U.R.σ := by
  filter_upwards [U.R.hit] with i hi
  exact (U.retain _).symm.trans (congrArg (width B) hi)
variable {ι : Type} {l : Filter ι} {q : ι → ℕ × U.D.Y} {w : ι → ℝ}
theorem toSlice (hq : Tendsto q l U.D.slices) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun t => U.indices (q t) (w t)) l B.slices :=
  (U.R.inc.tendsto_atTop.comp (tendsto_fst.comp hq)).prodMk (U.ordinary.comp (hq.prodMk hw))
theorem onSlice (hq : Tendsto q l U.D.slices) (hw : Tendsto w l (𝓝 0)) :
    (fun t => U.value (q t) (w t)) =ᶠ[l] fun t => B.slice (U.indices (q t) (w t)) :=
  ((hq.prodMk hw).eventually U.fixed).mono fun _ h => Prod.ext h rfl
theorem approach (hq : Tendsto q l U.D.slices) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun t => U.value (q t) (w t)) l B.ranges :=
  ((B.slice_limit _).comp (U.toSlice hq hw)).congr' (U.onSlice hq hw).symm
public def same (B : Box) (L : HitFloor) : Plan B L :=
  ⟨B,L,Change.same _,fun _ => rfl,Eventually.of_forall fun _ => rfl,by
    change Tendsto (fun p : (ℕ × B.Y) × ℝ => p.1.2) _ _
    exact tendsto_snd.comp tendsto_fst⟩
public def extend (R : B.Change D) (T : Plan D (L.pull R.inc.tendsto_atTop)) : Plan B L where
  D := T.D
  H := T.H
  R := (carry R L).compose T.R
  retain := T.retain
  fixed := by
    filter_upwards [(T.toSlice tendsto_fst tendsto_snd).eventually R.fixed,
      T.onSlice tendsto_fst tendsto_snd] with p he hs
    exact (congrArg (Prod.fst ∘ R.map) hs).trans he
  ordinary := (R.ordinary.comp (T.toSlice tendsto_fst tendsto_snd)).congr'
    ((T.onSlice tendsto_fst tendsto_snd).symm.mono fun _ he => congrArg (Prod.snd ∘ R.map) he)
end Plan
public def Terminal (D : Box) (t : D.Scalar) : Prop :=
  t = 0 ∨ ∃ (B : Chart) (a : Flags.Exponent B.n) (π : D.X × D.Y →L[ℝ] B.box.X × B.box.Y),
    t = B.W.monomial a ∘ π ∧ ∀ i, π (D.atHit i) = B.box.atHit i
public structure Pending (B : Box) (F : B.Scalar) (L : HitFloor) (k : ℕ) extends Plan B L where
  test : D.Scalar
  terminal : Terminal D test
  power : ℕ
  negligible : H.Negligible (test ∘ D.atHit)
  estimate : ∀ {ι : Type} {l : Filter ι} (q : ι → ℕ × D.Y) (w : Floor l), Tendsto q l D.slices →
    Tendsto (fun i => test (D.slice (q i)) / w.r i ^ power) l (𝓝 0) →
    Tendsto (fun i => F (toPlan.value (q i) (w.r i)) / w.r i ^ k) l (𝓝 0)
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.Pending
section -- module Hilbert16.Reexpansion.PendingLeaf
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External.Pending
open Elimination Box
variable {B D : Box} {L : HitFloor} {F G M : B.Scalar} {k : ℕ}
public def extend (R : B.Change D) (T : Pending D (F ∘ R.map) (L.pull R.inc.tendsto_atTop) k) :
    Pending B F L k where
  toPlan := T.toPlan.extend R
  test := T.test
  terminal := T.terminal
  power := T.power
  negligible := T.negligible
  estimate := T.estimate
public def factor {c : ℝ} (T : Pending B G L k)
    (he : ∀ᶠ t in B.slices, F (B.slice t) = M (B.slice t) * G (B.slice t))
    (hm : Tendsto (M ∘ B.slice) B.slices (𝓝 c)) : Pending B F L k where
  toPlan := T.toPlan
  test := T.test
  terminal := T.terminal
  power := T.power
  negligible := T.negligible
  estimate := by
    intro ι l q w hq h
    have hi := T.toPlan.toSlice hq w.zero
    have ht := (hm.comp hi).mul (T.estimate q w hq h)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [T.toPlan.onSlice hq w.zero,hi.eventually he] with i hs he
    dsimp only [comp_apply]
    rw [hs,he,mul_div_assoc]
public def identity (k : ℕ) (h : B.Identical F) (hs : Spreads B F) : Pending B F L k where
  toPlan := Plan.same B L
  test := 0
  terminal := Or.inl rfl
  power := 0
  negligible := Floor.negligible_of_zero (Eventually.of_forall fun _ => rfl)
  estimate := by
    intro ι l q w hq _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq.eventually hs,(tendsto_fst.comp hq).eventually h] with i hs he
    change 0 = F (B.slice (q i)) / _
    rw [hs he,zero_div]
variable {C : Chart} {f : C.Scalar}
public def small (H : C.W.First f) (h : L.Negligible (C.values (C.W.monomial H.order))) (k : ℕ) :
    Pending C.box f L k where
  toPlan := Plan.same C.box L
  test := C.W.monomial H.order
  terminal := Or.inr ⟨C,H.order,ContinuousLinearMap.id ℝ _,rfl,fun _ => rfl⟩
  power := k
  negligible := h
  estimate := by
    intro ι l q w hq he
    have ht := he.mul (H.limit.self_of_nhds.comp ((C.box.slice_limit _).comp hq))
    rw [zero_mul] at ht
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    change C.W.monomial H.order (C.box.slice (q i)) / w.r i^k *
      (f (C.box.slice (q i)) / C.W.monomial H.order (C.box.slice (q i))) = f (C.box.slice (q i)) / w.r i^k
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (C.W.pos _ _).ne']
theorem divide {a : Flags.Exponent C.n} (h : 0 ≤ a) (T : Pending C.box (C.W.normalize a f) L k) :
    Nonempty (Pending C.box f L k) := by
  rcases h.eq_or_lt with he | hp
  · rw [← he,Scales.normalize_zero] at T
    exact ⟨T⟩
  exact ⟨T.factor (Eventually.of_forall fun q => (mul_div_cancel₀ _ (C.W.pos _ _).ne').symm)
    ((C.W.small hp C.box.b).comp (C.box.slice_limit C.box.b))⟩
end Hilbert16.Reexpansion.External.Pending
end
end -- module Hilbert16.Reexpansion.PendingLeaf
section -- module Hilbert16.Reexpansion.PendingCast
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External.Plan
open Elimination Box
variable {B : Box} {A : B.Axis} {L : HitFloor}
variable (T : Plan A.rest L) {K : (B.X × A.E) × ℝ → ℝ}
  (C : Coordinate A.rest.ranges K A.t) (j : ℕ) (h : L.Negligible (fun i => K (A.rest.atHit i,A.z i)))
public def step : Coarse A L (external T.D T.H) := ⟨K,C,T.R,j,h⟩
public abbrev raised : Box where
  X := T.D.X
  Y := T.D.Y × ℝ
  free := T.D.free
  x := T.D.x
  y := fun i => (T.D.y i,(T.step C j h).residual i)
  b := (T.D.b,0)
  hx := T.D.hx
  hy := T.D.hy.prodMk_nhds (T.step C j h).lim
public abbrev drop (_T : Plan A.rest L) (z : ℕ × (_T.D.Y × ℝ)) := (z.1,z.2.1)
public def projection : (T.D.X × (T.D.Y × ℝ)) →L[ℝ] T.D.X × T.D.Y :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
theorem terminal {g : T.D.Scalar} (hg : Terminal T.D g) :
    Terminal (T.raised C j h) (g ∘ T.projection) := by
  rcases hg with rfl | ⟨U,a,π,rfl,he⟩
  · exact Or.inl rfl
  exact Or.inr ⟨U,a,π.comp T.projection,rfl,he⟩
public def heightInput (z : ℕ × (T.D.Y × ℝ)) (w : ℝ) := (T.value (T.drop z) w,w^j*z.2.2)
theorem argument (z : ℕ × (T.D.Y × ℝ)) (w : ℝ) :
    (T.step C j h).point (atWidth (T.raised C j h) z w) = T.heightInput j z w := by
  have he := T.retain (atWidth T.D (T.drop z) w)
  exact Prod.ext rfl (congrArg (fun u => u^j*z.2.2) he)
variable {ι : Type} {l : Filter ι} {q : ι → ℕ × (T.D.Y × ℝ)} {w : ι → ℝ}
theorem input_limit (hq : Tendsto q l (T.raised C j h).slices) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun i => T.heightInput j (q i) (w i)) l (A.rest.ranges ×ˢ 𝓝 0) := by
  have hs := ((hw.pow j).mul ((T.step C j h).u_limit.comp hq))
  rw [mul_zero] at hs
  exact (T.approach ((T.step C j h).lower.comp hq) hw).prodMk hs
public def raise : Plan B L where
  D := T.raised C j h
  H := T.H
  R := (T.step C j h).change
  retain := fun z => T.retain ((T.step C j h).param z)
  fixed := by
    have he : Tendsto (fun p : (ℕ × (T.D.Y × ℝ)) × ℝ => (T.drop p.1,p.2))
        ((T.raised C j h).slices ×ˢ 𝓝 0) (T.D.slices ×ˢ 𝓝 0) :=
      ((T.step C j h).lower.comp tendsto_fst).prodMk tendsto_snd
    exact he.eventually T.fixed
  ordinary := by
    have ht := T.input_limit C j h (l := (T.raised C j h).slices ×ˢ 𝓝 0) tendsto_fst tendsto_snd
    have ha := tendsto_snd.comp (A.put_limit.comp ((tendsto_fst.comp ht).prodMk (C.limit.comp ht)))
    exact ha.congr' (Eventually.of_forall fun p =>
      congrArg (fun z => (A.put (C.restore z)).2) (T.argument C j h p.1 p.2).symm)
theorem raise_value (z : ℕ × (T.D.Y × ℝ)) (w : ℝ) :
    (T.raise C j h).value z w = A.put (C.restore (T.heightInput j z w)) :=
  congrArg (A.put ∘ C.restore) (T.argument C j h z w)
end Hilbert16.Reexpansion.External.Plan
end
end -- module Hilbert16.Reexpansion.PendingCast
section -- module Hilbert16.Reexpansion.PendingStep
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B : Box} {A : B.Axis} {L : HitFloor} {F : B.Scalar} {m : ℕ}
namespace Plan
variable (T : Plan A.rest L) {K : (B.X × A.E) × ℝ → ℝ}
  (C : Coordinate A.rest.ranges K A.t) (j : ℕ) (h : L.Negligible (fun i => K (A.rest.atHit i,A.z i)))
  {ι : Type} {l : Filter ι} {q : ι → ℕ × (T.D.Y × ℝ)} (w : Floor l)
theorem restored (hq : Tendsto q l (T.raised C j h).slices) :
    Tendsto (fun i => K (C.restore (T.heightInput j (q i) (w.r i))) / w.r i ^ j) l (𝓝 0) := by
  refine ((T.step C j h).u_limit.comp hq).congr' ?_
  filter_upwards [(T.input_limit C j h hq w.zero).eventually C.large,w.pos] with i hi hp
  have he : K (C.restore (T.heightInput j (q i) (w.r i))) = w.r i^j*(q i).2.2 :=
    C.apply_restore hi
  rw [he,mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
  rfl
end Plan
namespace Pending
public def simple (C : A.Simple F) (h : L.Negligible (F ∘ B.atHit)) (k : ℕ) : Pending B F L k := by
  have hh : L.Negligible (fun i => A.field F (A.rest.atHit i,A.z i)) :=
    h.congr (Eventually.of_forall fun _ => congrArg F (Prod.ext rfl (A.read_coords _).symm))
  let T := Plan.same A.rest L
  refine ⟨T.raise C k hh,0,Or.inl rfl,0,Floor.negligible_of_zero (Eventually.of_forall fun _ => rfl),?_⟩
  intro ι l q w hq _
  refine (T.restored C k hh w hq).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg (fun z => F z / w.r i^k) (T.raise_value C k hh (q i) (w.r i)).symm
variable (C : A.Contacts F m) (k : ℕ) (hw : L.Negligible (A.w F m))
  (U : Pending A.rest C.H L (k*(2*m.factorial)+1))
set_option maxHeartbeats 600000 in
public def coarse : Pending B F L k where
  toPlan := U.toPlan.raise C.chart (k+1) hw
  test := U.test ∘ U.toPlan.projection
  terminal := U.toPlan.terminal C.chart (k+1) hw U.terminal
  power := U.power
  negligible := U.negligible
  estimate := by
    intro ι l q w hq he
    let T := U.toPlan
    let V := T.step C.chart (k+1) hw
    have hp := T.input_limit C.chart (k+1) hw hq w.zero
    let P := C.along (tendsto_fst.comp hp) (C.chart.limit.comp hp)
    have h₁ : w.Within (k+1) P.w :=
      Floor.within_of_ratio (T.restored C.chart (k+1) hw w hq)
    have h₂ : w.Within (k*(2*m.factorial)+1) P.H := by
      have ht := U.estimate (T.drop ∘ q) w (V.lower.comp hq) he
      apply Floor.within_of_ratio (u := 0)
      exact ht.congr' (Eventually.of_forall fun _ => rfl)
    have ht := P.coarse (lt_add_one k) h₁ h₂
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    exact congrArg (fun z => F z / w.r i^k) (T.raise_value C.chart (k+1) hw (q i) (w.r i)).symm
end Pending
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.PendingStep
section -- module Hilbert16.Reexpansion.PendingInduction
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {P : Language} {B : Chart} {F : B.Scalar} {L : HitFloor}
/-- Properties of the terminal factor that can be carried
through the construction without additional classifications. -/
public structure Terminals (P : Language) (Z : (D : Box) → HitFloor → D.Scalar → Prop) : Prop where
  zero : ∀ D L, Z D L 0
  small : ∀ (B : Chart) (F : B.Scalar) (H : B.W.First F) (L : HitFloor),
    P.normal B (B.W.normalize H.order F) → L.Negligible (B.values (B.W.monomial H.order)) →
      Z B.box L (B.W.monomial H.order)
  raised : ∀ {B : Box} {A : B.Axis} {L : HitFloor} (T : Plan A.rest L) {K}
    (C : Coordinate A.rest.ranges K A.t) (j : ℕ) (h : L.Negligible (fun i => K (A.rest.atHit i,A.z i)))
    (t : T.D.Scalar), Z T.D T.H t → Z (T.raised C j h) T.H (t ∘ T.projection)
theorem pending_with {Z : (D : Box) → HitFloor → D.Scalar → Prop} (z : Terminals P Z)
    (h : P.Skeleton B F L) (ha : Spreads B.box F) (k : ℕ) :
    ∃ T : Pending B.box F L k, Z T.D T.H T.test := by
  induction h generalizing k with
  | sub σ hs _ ih =>
    obtain ⟨T,hT⟩ := ih (ha.sub hs) k
    exact ⟨Pending.extend (Change.subseq _ σ hs) T,hT⟩
  | identity he => exact ⟨Pending.identity k he ha,z.zero _ _⟩
  | small H hd hm => exact ⟨Pending.small H hm k,z.small _ _ H _ hd hm⟩
  | @divide B F L H ho _ _ ih =>
    have ht := ih (ha.normalize _ H.order) k
    rcases ho.eq_or_lt with he | hp
    · rwa [← he,Scales.normalize_zero] at ht
    obtain ⟨T,hT⟩ := ht
    exact ⟨T.factor (Eventually.of_forall fun q => (mul_div_cancel₀ _ (B.W.pos _ _).ne').symm)
      ((B.W.small hp B.box.b).comp (B.box.slice_limit B.box.b)),hT⟩
  | simple _ _ C hh => exact ⟨Pending.simple C hh k,z.zero _ _⟩
  | @coarse B F L A m S _ hw _ _ ih =>
    obtain ⟨T,hT⟩ := ih (spreads (analytic_mass S.C)) (k*(2*m.factorial)+1)
    exact ⟨Pending.coarse S.C k hw T,z.raised T.toPlan S.C.chart (k+1) hw _ hT⟩
  | @rescale B F L A m S _ T _ _ ih =>
    obtain ⟨V,hV⟩ := ih (spreads T.expanded.analytic) k
    have hz := (slice_small T.monomial T.small).pow m
    exact ⟨Pending.extend T.range.change
      (V.factor (M := T.R.width^m) (Box.Axis.Calibrated.factor T.monomial).symm hz),hV⟩
theorem pending (h : P.Skeleton B F L) (ha : Spreads B.box F) (k : ℕ) :
    Nonempty (Pending B.box F L k) := by
  have ht : Terminals P (fun _ _ _ => True) := by constructor <;> intros <;> trivial
  obtain ⟨T,_⟩ := pending_with ht h ha k
  exact ⟨T⟩
/-- For the lower negligible call, analyticity of the
transverse coefficient mass is automatic. -/
theorem pending_centre {A : B.box.Axis} {m : ℕ} {S : Site B F A m} {hw : L.Visible S.w}
    (h : P.Skeleton S.lower S.C.H (S.floor hw)) (k : ℕ) : Nonempty (Pending A.rest S.C.H (S.floor hw) k) :=
  pending h (spreads (analytic_mass S.C)) k
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.PendingInduction
section -- module Hilbert16.Reexpansion.Placement
noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B : Box} {L : HitFloor} {k : ℕ} {F : B.Scalar}
public structure Placement (T : Pending B F L k) (D : Chart) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  map : D.box.X × D.box.Y → (T.D.X × ℝ) × T.D.Y
  hit : ∀ᶠ i in atTop, map (D.box.atHit i) = (external T.D T.H).atHit (σ i)
  fixed : ∀ᶠ t in D.box.slices, (map (D.box.slice t)).1.1 = T.D.x (σ t.1)
  ordinary : Tendsto (fun t => (map (D.box.slice t)).2) D.box.slices (𝓝 T.D.b)
  width_mono : D.Monomial (width T.D ∘ map)
  test_mono : T.test = 0 ∨ D.Monomial (T.test ∘ input T.D ∘ map)
  pos : ∀ᶠ t in D.box.slices, 0 < width T.D (map (D.box.slice t))
namespace Placement
variable {T : Pending B F L k} {D : Chart} (V : Placement T D)
public def scale := width T.D ∘ V.map
public def place := T.R.map ∘ V.map
public def restore := input B ∘ V.place
public def sample (q : ℕ × D.box.Y) := (V.σ q.1,(V.map (D.box.slice q)).2)
theorem sample_limit : Tendsto V.sample D.box.slices T.D.slices :=
  (V.inc.tendsto_atTop.comp tendsto_fst).prodMk V.ordinary
theorem scale_small : Tendsto (V.scale ∘ D.box.slice) D.box.slices (𝓝 0) := by
  apply slice_small V.width_mono
  refine (T.H.zero.comp V.inc.tendsto_atTop).congr' ?_
  exact V.hit.mono fun _ hi => congrArg (width T.D) hi.symm
public def floor : Floor D.box.slices := ⟨V.scale ∘ D.box.slice,V.pos,V.scale_small⟩
theorem at_width : ∀ᶠ t in D.box.slices,
    V.map (D.box.slice t) = atWidth T.D (V.sample t) (V.floor.r t) :=
  V.fixed.mono fun _ h => Prod.ext (Prod.ext h rfl) rfl
theorem test_zero : Tendsto (fun t => T.test (T.D.slice (V.sample t)) / V.floor.r t ^ T.power)
    D.box.slices (𝓝 0) := by
  rcases V.test_mono with h | h
  · simp only [h,Pi.zero_apply,zero_div]
    exact tendsto_const_nhds
  have hm := (T.negligible.div (T.H.visible_r.pow T.power)).zero.comp V.inc.tendsto_atTop
  have hi : Tendsto (fun i => T.test (input T.D (V.map (D.box.atHit i))) / V.scale (D.box.atHit i)^T.power)
      atTop (𝓝 0) := by
    refine hm.congr' ?_
    filter_upwards [V.hit] with i hi
    exact congrArg (fun z => T.test (input T.D z) / width T.D z ^ T.power) hi.symm
  have ht := h.small_ratio V.width_mono T.power hi
  refine ht.congr' ?_
  filter_upwards [V.at_width] with q hq
  exact congrArg (fun z => T.test (input T.D z) / V.floor.r q ^ T.power) hq
theorem output : V.restore ∘ D.box.slice =ᶠ[D.box.slices]
    fun t => T.toPlan.value (V.sample t) (V.floor.r t) :=
  V.at_width.mono fun _ he => congrArg (input B ∘ T.R.map) he
theorem arrives : Tendsto (V.restore ∘ D.box.slice) D.box.slices B.ranges :=
  (T.toPlan.approach V.sample_limit V.scale_small).congr' V.output.symm
theorem old_free : ∀ᶠ t in D.box.slices, (V.restore (D.box.slice t)).1 = B.x (T.R.σ (V.σ t.1)) :=
  (V.output.trans (T.toPlan.onSlice V.sample_limit V.scale_small)).mono fun _ hi => congrArg Prod.fst hi
theorem estimate : Tendsto (fun t => F (V.restore (D.box.slice t)) / V.scale (D.box.slice t)^k)
    D.box.slices (𝓝 0) :=
  (T.estimate V.sample V.floor V.sample_limit V.test_zero).congr'
    (V.output.symm.mono fun t ht => congrArg (fun z => F z / V.floor.r t ^ k) ht)
end Placement
end Hilbert16.Reexpansion.External
end
end -- module Hilbert16.Reexpansion.Placement
section -- module Hilbert16.Insertion.Insert
noncomputable section
open Filter Function Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Reexpansion.External
/-- This map can increase ordinary dimension by one
when the new log has a bounded residual. -/
public structure Insert (B : Box) (L : HitFloor) (D : Chart) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  dim : D.box.dim ≤ B.dim + 1
  old : D.box.X × D.box.Y → B.X × B.Y
  width : D.Scalar
  hit : ∀ᶠ i in atTop, old (D.box.atHit i) = B.atHit (σ i) ∧ width (D.box.atHit i) = L.r (σ i)
  cont : ∀ᶠ i in atTop, ContinuousAt old (D.box.atHit i) ∧ ContinuousAt width (D.box.atHit i)
  unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), old z = old (D.box.atHit i) →
    width z = width (D.box.atHit i) → z = D.box.atHit i
  fixed : ∀ᶠ q in D.box.slices, (old (D.box.slice q)).1 = B.x (σ q.1)
  ordinary : Tendsto (fun q => (old (D.box.slice q)).2) D.box.slices (𝓝 B.b)
  mono : D.Monomial width
  pos : ∀ᶠ t in D.box.slices, 0 < width (D.box.slice t)
namespace Extension
variable {α : Type} {D : System α} {L : HitFloor} (T : Extension D (clock L))
theorem at_width : ∀ᶠ i in atTop, T.width (T.E.box.atHit i) = L.r (T.σ i) := by
  filter_upwards [T.at_log,T.inc.tendsto_atTop.eventually L.pos] with i he hp
  simp only [width,comp_apply,Pi.neg_apply,he,clock,neg_neg,Real.exp_log hp]
theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (T.E.box.atHit i), T.old z = T.old (T.E.box.atHit i) →
    T.width z = T.width (T.E.box.atHit i) → z = T.E.box.atHit i := by
  filter_upwards [T.regular] with i hi
  let p := T.E.box.atHit i
  let e := (LinearEquiv.ofBijective (fderiv ℝ T.back p).toLinearMap hi).toContinuousLinearEquiv
  have h : HasStrictFDerivAt T.back (e : Space T.E.f →L[ℝ] Space D.f × ℝ) p :=
    (T.add.analytic T.E.M.valid _).hasStrictFDerivAt
  filter_upwards [h.eventually_left_inverse] with z hz he hw
  have ht : T.back z = T.back p := Prod.ext he (neg_injective (Real.exp_injective hw))
  rw [ht,h.localInverse_apply_image] at hz
  exact hz.symm
public def insert : Insert D.box L T.E.chart where
  σ := T.σ
  inc := T.inc
  dim := T.count
  old := T.old
  width := T.width
  hit := T.at_width.mono fun i hi => ⟨T.hit i,hi⟩
  cont := Eventually.of_forall fun _ => ⟨T.old.continuous.continuousAt,
    ((T.add.log_spec T.E.M.valid).1 _).neg.rexp.continuousAt⟩
  unique := T.unique
  fixed := Eventually.of_forall fun q => by
    have he := congrArg Prod.fst (T.hit q.1)
    exact he
  ordinary := by
    change Tendsto (fun q : ℕ × T.E.box.Y => T.add.second q.2) _ _
    rw [← T.base]
    exact (T.add.second.continuous.tendsto _).comp tendsto_snd
  mono := T.mono
  pos := Eventually.of_forall fun _ => Real.exp_pos _
end Extension
public def Placeable (B : Box) (L : HitFloor) (u : B.Scalar) : Prop :=
  ∃ D : Chart, ∃ T : Insert B L D, u = 0 ∨ D.Monomial (u ∘ T.old)
theorem placeable {α : Type} (B : System α) (L : HitFloor) (a : Flags.Exponent (B.n+1)) :
    Placeable B.box L (B.W.monomial a) := by
  obtain ⟨T⟩ := extension B (clock L)
  exact ⟨T.E.chart,T.insert,Or.inr (T.old_monomial a)⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Insert
section -- module Hilbert16.Insertion.Zero
noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion
public abbrev independent (B : Box) (L : HitFloor) : Box where
  X := B.X × ℝ
  Y := B.Y
  free := B.free ×ˢ atTop
  x := fun i => (B.x i,clock L i)
  y := B.y
  b := B.b
  hx := B.hx.prodMk (time L)
  hy := B.hy
variable (B : Box) (L : HitFloor)
public def oneScale : Scales (independent B L) 1 where
  Z := fun _ q => q.1.2
  grows := fun _ _ => tendsto_snd.comp tendsto_fst
  separated := fun _ i j h => (by omega)
public abbrev simpleChart : Chart := ⟨independent B L,1,oneScale B L⟩
public def raw : Insert B L (simpleChart B L) where
  σ := id
  inc := strictMono_id
  dim := Nat.le_succ _
  old := External.input B
  width := fun q => Real.exp (-q.1.2)
  hit := by
    filter_upwards [L.pos] with i hi
    refine ⟨rfl,?_⟩
    change Real.exp (-clock L i) = L.r i
    rw [clock,neg_neg,Real.exp_log hi]
  cont := Eventually.of_forall fun _ => ⟨(External.input_cont B).continuousAt,continuousAt_fst.snd.neg.rexp⟩
  unique := by
    refine Eventually.of_forall fun _ => Eventually.of_forall fun z hu hw => ?_
    have hh := neg_injective (Real.exp_injective hw)
    exact (External.both _ _).symm.trans ((congrArg₂ (External.pair B) hu hh).trans (External.both _ _))
  fixed := Eventually.of_forall fun _ => rfl
  ordinary := tendsto_snd
  mono := by
    let a : Flags.Exponent 1 := toLex (fun _ => 1)
    have h : (oneScale B L).monomial a = (fun q => Real.exp (-q.1.2)) := by
      funext q
      simp [Scales.monomial,Scales.charge,a,oneScale]
    rw [← h]
    exact ⟨a,(simpleChart B L).basic a⟩
  pos := Eventually.of_forall fun _ => Real.exp_pos _
theorem placeable_zero : Placeable B L 0 := ⟨simpleChart B L,raw B L,Or.inl rfl⟩
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Zero
section -- module Hilbert16.Insertion.Residual
noncomputable section
open Filter Function Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {Y : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
public structure Residual (Y : Type) [TopologicalSpace Y] where
  y : ℕ → Y
  b : Y
  hy : Tendsto y atTop (𝓝 b)
namespace Residual
variable (S : Residual Y)
public def sub (σ : ℕ → ℕ) (h : StrictMono σ) : Residual Y := ⟨S.y ∘ σ,S.b,S.hy.comp h.tendsto_atTop⟩
public abbrev box (B : Box) : Box where
  X := B.X
  Y := B.Y × Y
  free := B.free
  x := B.x
  y := fun i => (B.y i,S.y i)
  b := (B.b,S.b)
  hx := B.hx
  hy := B.hy.prodMk_nhds S.hy
public def proj (B : Box) : (S.box B).X × (S.box B).Y →L[ℝ] B.X × B.Y :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
theorem proj_limit (B : Box) (y : (S.box B).Y) :
    Tendsto (S.proj B) ((S.box B).free ×ˢ 𝓝 y) (B.free ×ˢ 𝓝 y.1) :=
  tendsto_fst.prodMk ((continuous_fst.tendsto y).comp tendsto_snd)
theorem slice_limit (B : Box) :
    Tendsto (fun t : ℕ × (S.box B).Y => (t.1,t.2.1)) (S.box B).slices B.slices :=
  tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
public def scales (D : Chart) : Scales (S.box D.box) D.n where
  Z := fun i => D.W.Z i ∘ S.proj D.box
  grows := fun y i => (D.W.grows _ i).comp (S.proj_limit D.box y)
  separated := fun y i j h => (D.W.separated _ i j h).comp_tendsto (S.proj_limit D.box y)
public abbrev chart (D : Chart) : Chart := ⟨S.box D.box,D.n,S.scales D⟩
theorem pull (D : Chart) (a : Flags.Exponent D.n) :
    (S.scales D).monomial a = D.W.monomial a ∘ S.proj D.box := by
  funext q
  simp only [Scales.monomial,Scales.charge,Finset.sum_apply,Pi.smul_apply,comp_apply,scales]
theorem mono {D : Chart} {u : D.Scalar} (h : D.Monomial u) :
    (S.chart D).Monomial (u ∘ S.proj D.box) := by
  obtain ⟨a,c,hc,ht⟩ := h
  refine ⟨a,c,hc,?_⟩
  change Tendsto ((S.scales D).normalize a _ ∘ _) _ _
  rw [Scales.normalize,S.pull]
  exact ht.comp (S.slice_limit D.box)
variable {B : Box} {L : HitFloor} {D : Chart} (T : Insert B L D)
public abbrev dest := S.sub T.σ T.inc
public abbrev point := T.old ∘ (S.dest T).proj D.box
public def insert : Insert (S.box B) L ((S.dest T).chart D) where
  σ := T.σ
  inc := T.inc
  dim := by
    change Module.finrank ℝ (D.box.Y × Y) ≤ Module.finrank ℝ (B.Y × Y) + 1
    simp only [Module.finrank_prod]
    have := T.dim
    unfold Box.dim at this
    omega
  old := fun z => ((S.point T z).1,(S.point T z).2,z.2.2)
  width := T.width ∘ (S.dest T).proj D.box
  hit := T.hit.mono fun i h => by
    have he := congrArg (fun v => (v.1,v.2,S.y (T.σ i))) h.1
    exact ⟨he,h.2⟩
  cont := by
    filter_upwards [T.cont] with i hi
    let q := ((S.dest T).box D.box).atHit i
    let π := (S.dest T).proj D.box
    have hs : ContinuousAt (S.point T) q := hi.1.comp (f := π) (x := q) π.continuous.continuousAt
    exact ⟨hs.fst.prodMk (hs.snd.prodMk continuousAt_snd.snd),hi.2.comp (f := π) (x := q) π.continuous.continuousAt⟩
  unique := by
    filter_upwards [T.unique] with i hi
    let q := ((S.dest T).box D.box).atHit i
    filter_upwards [(((S.dest T).proj D.box).continuous.tendsto q).eventually hi] with z hz he hw
    have hx := hz (congrArg (S.proj B) he) hw
    have hy := congrArg (fun t => t.2.2) he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hx
    exact Prod.ext h₁ (Prod.ext h₂ hy)
  fixed := ((S.dest T).slice_limit D.box).eventually T.fixed
  ordinary := (T.ordinary.comp ((S.dest T).slice_limit _)).prodMk_nhds
    ((continuous_snd.tendsto _).comp tendsto_snd)
  mono := (S.dest T).mono T.mono
  pos := ((S.dest T).slice_limit _).eventually T.pos
theorem placeable {u : B.Scalar} (h : Placeable B L u) : Placeable (S.box B) L (u ∘ S.proj B) := by
  obtain ⟨D,T,he⟩ := h
  refine ⟨_,S.insert T,?_⟩
  rcases he with rfl | he
  · exact Or.inl rfl
  exact Or.inr ((S.dest T).mono he)
end Residual
end Hilbert16.Insertion
end
end -- module Hilbert16.Insertion.Residual
end
namespace H16_SM
open scoped Classical Topology
public def m8 : Prop := type_of% @Hilbert16.Insertion.Residual.placeable
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m8
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 => h2 hc a1 a2 a5 a6 a7 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
