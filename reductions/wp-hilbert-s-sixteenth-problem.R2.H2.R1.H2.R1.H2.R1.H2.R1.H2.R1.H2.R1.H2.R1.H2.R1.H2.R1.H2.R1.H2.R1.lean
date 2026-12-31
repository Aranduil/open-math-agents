import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD) & rkirov/jordan_pick (Apache-2.0); v2[12] wrapped on R_A. -/
section
variable [_ca : H16CutA]
section
open scoped Classical Topology
open Hilbert16 Set Function Topology MeasureTheory
namespace Hilbert16.Defects
private theorem collarFactor_pos : ∀ (K R c ρ : Real),LT.lt (0 : Real) (collarFactor K R c ρ) := @H16CutA.t14 _ca
private theorem poly_exp : ∀ (C : Real) (N : Nat) {a : Real},LT.lt (0 : Real) a → Filter.Eventually (fun (x : Real) => LE.le (HMul.hMul C (HPow.hPow x N)) (Real.exp (HMul.hMul a x))) Filter.atTop := @H16CutA.t17 _ca
end Hilbert16.Defects
namespace Hilbert16.Defects.Track
private theorem le : ∀ {S : Set Real} {M : Real} {n : Nat} {i j : Fin (HAdd.hAdd n (1 : Nat))} {F : Fin (HAdd.hAdd n (1 : Nat)) → Real → Real},Defects.Track S M F i → ∀ {k : Fin (HAdd.hAdd n (1 : Nat))} {u : Real},LE.le k j → Membership.mem S u → LE.le (F k u) (F j u) := @H16CutA.t12 _ca
end Hilbert16.Defects.Track
namespace Hilbert16.Expansion.Bounded
private theorem subexp : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Bounded l f → Filter.Eventually (fun (x : X) => LE.le (0 : Real) (V x)) l → Expansion.Subexponential l V f := @H16CutA.t152 _ca
end Hilbert16.Expansion.Bounded
namespace Hilbert16.Expansion.Decays
private theorem exp_sub_one : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Expansion.Decays l V fun (x : X) => HSub.hSub (Complex.exp (f x)) (1 : Complex) := @H16CutA.t155 _ca
private theorem tendsto : ∀ {X : Type} {l : Filter X} {V : X → Real} {f : X → Complex},Expansion.Decays l V f → Filter.Tendsto V l Filter.atTop → Filter.Tendsto f l (nhds (0 : Complex)) := @H16CutA.t156 _ca
end Hilbert16.Expansion.Decays
namespace Hilbert16.Flags
private theorem analytic_re_real : ∀ {f : Complex → Complex} {u : Real},AnalyticAt Complex f (Complex.ofReal u) → AnalyticAt Real (fun (t : Real) => Complex.re (f (Complex.ofReal t))) u := @H16CutA.t401 _ca
private theorem controls_of_remainder : ∀ {β : Type} {g : Filter β} {x y : β → Real} {c : Real},LT.lt (0 : Real) c → Filter.Tendsto y g Filter.atTop → Asymptotics.IsLittleO g (HSub.hSub x (HSMul.hSMul c y)) y → And (Filter.Eventually (fun (a : β) => And (LE.le (HMul.hMul (HDiv.hDiv c (2 : Real)) (y a)) (x a)) (LE.le (x a) (HMul.hMul (HMul.hMul (2 : Real) c) (y a)))) g) (Asymptotics.IsBigO g y x) := @H16CutA.t402 _ca
private theorem correction_analytic : ∀ {z : Complex},LT.lt (0 : Real) (Complex.re z) → ∀ (K : Real),AnalyticAt Complex (correction K) z := @H16CutA.t403 _ca
private theorem correction_compare : ∀ {z : Complex},LT.lt (0 : Real) (Complex.re z) → LE.le (abs (Complex.im z)) (HDiv.hDiv Real.pi (2 : Real)) → ∀ {K K' : Real},LE.le (2 : Real) K → LE.le K K' → LE.le (HMul.hMul (2 : Real) K') (Norm.norm z) → LE.le (2 : Real) (Real.log (Norm.norm z)) → LE.le (HMul.hMul (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) (HSub.hSub K' K))) (Complex.re (correction K' z))) (HMul.hMul (HAdd.hAdd (1 : Real) (HSub.hSub K' K)) (Complex.re (correction K z))) := @H16CutA.t404 _ca
private theorem correction_lower : ∀ {z : Complex},LT.lt (0 : Real) (Complex.re z) → LE.le (abs (Complex.im z)) (HDiv.hDiv Real.pi (2 : Real)) → ∀ {K : Real},LE.le (2 : Real) K → LE.le (HMul.hMul (2 : Real) K) (Norm.norm z) → LE.le (HDiv.hDiv (Norm.norm (Complex.exp z)) (HMul.hMul (2 : Real) (HPow.hPow (Norm.norm z) (HAdd.hAdd K (1 : Real))))) (Complex.re (correction K z)) := @H16CutA.t405 _ca
private theorem norm_correction : ∀ (K : Real) {z : Complex},LT.lt (0 : Real) (Norm.norm z) → Eq (Norm.norm (correction K z)) (HDiv.hDiv (Norm.norm (Complex.exp z)) (HPow.hPow (Norm.norm z) K)) := @H16CutA.t411 _ca
private theorem point_deriv : ∀ (u v : Real),HasDerivAt (point u) Complex.I v := @H16CutA.t412 _ca
@[simp] private theorem point_zero : ∀ (u : Real),Eq (point u (0 : Real)) (Complex.ofReal u) := @H16CutA.t413 _ca
private theorem signed_eq_abs : ∀ {v t : Real},LE.le (0 : Real) (signed v t) → Eq (signed v t) (abs t) := @H16CutA.t415 _ca
private theorem slab_width : ∀ {β : Type} {g : Filter β} {w : β → Real},Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (Prod.snd p)) (w (Prod.fst p))) (slab g w) := @H16CutA.t416 _ca
private theorem sq_exp_littleO : ∀ {β : Type} {g : Filter β} {x : β → Real},Filter.Tendsto x g Filter.atTop → Asymptotics.IsLittleO g (square x) (comp Real.exp x) := @H16CutA.t417 _ca
private theorem zero_width : ∀ {β : Type} (g : Filter β) (x : β → Real),Width g (0 : β → Real) x := @H16CutA.t419 _ca
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout
private theorem analyticAt_iterate_cexp : ∀ (m : Nat) (s : Complex),AnalyticAt Complex (Nat.iterate Complex.exp m) s := @H16CutA.t334 _ca
private theorem exists_request : ∀ (M C U ε J : Real),LE.le (2 : Real) U → LT.lt (0 : Real) ε → Exists fun (K : Real) => Exists fun (N : Nat) => Request M C U ε J K N := @H16CutA.t337 _ca
private theorem forward_band_geometry : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (i : Fin (HAdd.hAdd n (1 : Nat))) (B M : Real) {A : Real} (U : Real) [Filter.NeBot l],LE.le (0 : Real) A → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → ∀ (m : Nat),pathBandGeometry L a b i B A K m) l := @H16CutA.t340 _ca
private theorem forward_controlled : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i : Fin (HAdd.hAdd n (1 : Nat))} {B M : Real} [Filter.NeBot l] {w : Packet L B M → Real},Flags.Width (packets L B M) w (Ray.D (forward L B M) i) → Ray.Controlled (forward L B M) w i := @H16CutA.t341 _ca
private theorem forward_smooth : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (B M : Real),Ray.Smooth (forward L B M) := @H16CutA.t345 _ca
private theorem holomorphic_geometry : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) (i : Fin (HAdd.hAdd n (1 : Nat))) (B : Real) {C A ε : Real} [Filter.NeBot l] (M U : Real),LT.lt (HDiv.hDiv Real.pi (2 : Real)) C → LE.le (0 : Real) A → LT.lt (0 : Real) ε → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → Geometry L a b i B C A K ε) l := @H16CutA.t347 _ca
private theorem packets_sector : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i : Fin (HAdd.hAdd n (1 : Nat))} {C : Real} (B M : Real) {P : α → (Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex) → Complex → Prop},(have R := forward L (HAdd.hAdd B (1 : Real)) M; Filter.Eventually (fun (p : Prod (Packet L (HAdd.hAdd B (1 : Real)) M) Real) => P (Prod.fst (Prod.fst p)) (Subtype.val (Prod.fst (Prod.snd (Prod.fst p)))) (Flags.point (Subtype.val (Prod.snd (Prod.snd (Prod.fst p)))) (Prod.snd p))) (Ray.sector R (Ray.strip R i C) i)) → Filter.Eventually (fun (a : α) => ∀ (b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex),Holo L (HAdd.hAdd B (1 : Real)) M b → ∀ (z : Complex),Membership.mem (angularStrip L a b i B C) z → LE.le (abs (Complex.im (path L a b i z))) (HDiv.hDiv Real.pi (2 : Real)) → P a b z) l := @H16CutA.t351 _ca
private theorem path_analytic : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} {p : Fin (HAdd.hAdd n (1 : Nat))},(∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j p → dep L j → AnalyticAt Complex (b j) s) → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j p → capped L j → Ne (denominator L a b j s) (0 : Complex)) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),LE.le i p → AnalyticAt Complex (path L a b i) s := @H16CutA.t352 _ca
private theorem path_analytic_real : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex},Ready L a → ∀ (u : Real),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (Complex.im (b i (Complex.ofReal u))) (0 : Real)) → (∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → AnalyticAt Complex (b i) (Complex.ofReal u)) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),AnalyticAt Complex (path L a b i) (Complex.ofReal u) := @H16CutA.t353 _ca
private theorem path_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Eq (path L a b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (path L a b i s)) := @H16CutA.t354 _ca
private theorem sideFn_conj : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} (L : Flags.Layout f l n) {i : Fin (HAdd.hAdd n (1 : Nat))} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {s : Complex} (a : α),(∀ (i : Fin (HAdd.hAdd n (1 : Nat))),dep L i → Eq (b i (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (b i s))) → LT.lt (0 : Real) (Complex.re (path L a b i s)) → ∀ (A K : Real),Eq (sideFn L a b i A K (DFunLike.coe (starRingEnd Complex) s)) (DFunLike.coe (starRingEnd Complex) (sideFn L a b i A K s)) := @H16CutA.t356 _ca
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.Along
private theorem collar_size : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T p : Real} {N : Nat} {z : Complex},Flags.Layout.Along L a b M A B C U ε N i T → Membership.mem (Icc (2 : Real) U) p → Flags.Layout.FirstSector L a b B C i z → LE.le (HDiv.hDiv (HMul.hMul (HMul.hMul (1 / 64 : Real) (Real.exp (Flags.Layout.realPath L a b (Flags.Layout.prev i) (Complex.re z)))) (Flags.Layout.speedAt L a b i (Complex.re z))) (Flags.Layout.rate L a b i (Complex.re z))) (Complex.re (Flags.Layout.sideFn L a b (Flags.Layout.prev i) A p z)) := @H16CutA.t196 _ca
private theorem collar_weight : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat},Flags.Layout.Along L a b M A B C U ε N i T → ∀ {u : Real},LE.le (Neg.neg B) u → Eq (HMul.hMul (Flags.Layout.targetWeight L a b i u) (Flags.Layout.collarSize L a b i u)) (HDiv.hDiv (Flags.Layout.junctionWeight L a b i u) (64 : Real)) := @H16CutA.t197 _ca
private theorem speed_fast : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {M A B C U ε T : Real} {N : Nat},Flags.Layout.Along L a b M A B C U ε N i T → ∀ {u : Real},LE.le (Neg.neg B) u → LE.le (1 : Real) (Flags.Layout.speedAt L a b i u) := @H16CutA.t203 _ca
end Hilbert16.Flags.Layout.Along
namespace Hilbert16.Flags.Layout.Approach
private theorem anchors : ∀ {α : Type} {β : Type} {l : Filter α} {m : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : β → α} {u : β → Real},Flags.Layout.Approach L m a u → ∀ [Filter.NeBot l],Filter.Eventually (fun (x : β) => Flags.Layout.FixedAnchor L (a x)) m := @H16CutA.t205 _ca
end Hilbert16.Flags.Layout.Approach
namespace Hilbert16.Flags.Layout.Fixed
private theorem pos : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → LT.lt (0 : Real) M := @H16CutA.t222 _ca
private theorem real_bounds : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {r : Fin (HAdd.hAdd n (1 : Nat))} {M : Real} {L : Flags.Layout f l n},Flags.Layout.Fixed L M → ∀ {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.dep L r → Filter.Eventually (fun (a : β) => And (LE.le (Flags.Layout.Ray.F R r a) (HMul.hMul M (Flags.Layout.Ray.Z R (Flags.Layout.child L r) a))) (LE.le (Flags.Layout.Ray.Z R (Flags.Layout.child L r) a) (HMul.hMul M (Flags.Layout.Ray.F R r a)))) g := @H16CutA.t223 _ca
end Hilbert16.Flags.Layout.Fixed
namespace Hilbert16.Flags.Layout.Geometry
private theorem domain_eq : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → Eq (Flags.Layout.domain L a b i B C A K) (Flags.region B (Flags.Layout.sideLevel L a b i A K)) := @H16CutA.t229 _ca
private theorem even : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → ∀ {u v : Real},LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv C (Flags.Layout.rate L a b i u)) → Eq (Flags.Layout.sideRe L a b i A K u (abs v)) (Flags.Layout.sideRe L a b i A K u v) := @H16CutA.t231 _ca
private theorem sign : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B C A K ε : Real},Flags.Layout.Geometry L a b i B C A K ε → ∀ {u v : Real},LE.le (Neg.neg B) u → LE.le (abs v) (HDiv.hDiv (Min.min C (2 : Real)) (Flags.Layout.rate L a b i u)) → And (Iff (LT.lt (0 : Real) (Flags.Layout.sideRe L a b i A K u v)) (LT.lt (abs v) (Flags.Layout.sideLevel L a b i A K u))) (Iff (LT.lt (Flags.Layout.sideRe L a b i A K u v) (0 : Real)) (LT.lt (Flags.Layout.sideLevel L a b i A K u) (abs v))) := @H16CutA.t233 _ca
end Hilbert16.Flags.Layout.Geometry
namespace Hilbert16.Flags.Layout.Ray
private theorem Z_pos : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (a : β),LT.lt (0 : Real) (Z R i a) := @H16CutA.t305 _ca
private theorem in_sector : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} (R : Flags.Layout.Ray L g),Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (angle R i p)) (HDiv.hDiv Real.pi (2 : Real))) (sector R w i) := @H16CutA.t306 _ca
private theorem later_re : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (A : Real) (p : Prod β Real),Eq (Complex.re (Flags.sample (later R i A) p)) (HMul.hMul A (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => realZ R j p)) := @H16CutA.t307 _ca
private theorem realZ_eq : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (p : Prod β Real),Eq (realZ R i p) (HMul.hMul (Norm.norm (Flags.sample (cZ R i) p)) (Real.cos (angle R i p))) := @H16CutA.t308 _ca
private theorem sector_fst : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} (R : Flags.Layout.Ray L g),Filter.Tendsto Prod.fst (sector R w i) g := @H16CutA.t309 _ca
private theorem side_margin_grows : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (U : Real),Filter.Tendsto (margin R i U) g Filter.atTop := @H16CutA.t310 _ca
private theorem side_re : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} (R : Flags.Layout.Ray L g) (i : Fin (HAdd.hAdd n (1 : Nat))) (A K : Real) (p : Prod β Real),Eq (Complex.re (Flags.sample (side R i A K) p)) (HSub.hSub (HSub.hSub (realZ R i p) (Complex.re (Flags.sample (later R i A) p))) (Complex.re (Flags.sample (corr R i K) p))) := @H16CutA.t311 _ca
end Hilbert16.Flags.Layout.Ray
namespace Hilbert16.Flags.Layout.Ray.Controlled
private theorem mono : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Controlled R w i → LE.le j i → Flags.Layout.Ray.Controlled R w j := @H16CutA.t264 _ca
end Hilbert16.Flags.Layout.Ray.Controlled
namespace Hilbert16.Flags.Layout.Ray.Rates
private theorem W_grows : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Rates R i → Filter.Tendsto (Flags.Layout.Ray.W R i) g Filter.atTop := @H16CutA.t265 _ca
private theorem W_small : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i j : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Rates R i → Flags.Layout.Ray.Rates R j → LT.lt j i → Asymptotics.IsLittleO g (Flags.Layout.Ray.W R j) (Flags.Layout.Ray.W R i) := @H16CutA.t266 _ca
end Hilbert16.Flags.Layout.Ray.Rates
namespace Hilbert16.Flags.Layout.Ray.Slice
private theorem bounds : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} {m : Nat} (S : Flags.Layout.Ray.Slice R w q),Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → Flags.Layout.dep L j → Flags.Jet m q (time S) (test S j) (1 : γ → Real) (1 : γ → Real)) → Bounds S m i := @H16CutA.t272 _ca
private theorem line_analytic : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} (S : Flags.Layout.Ray.Slice R w q) (a : γ) (v : Real),AnalyticAt Real (line S a) v := @H16CutA.t276 _ca
private theorem line_deriv : ∀ {α : Type} {β : Type} {γ : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {q : Filter γ} {R : Flags.Layout.Ray L g} {w : β → Real} (S : Flags.Layout.Ray.Slice R w q) (a : γ) (v : Real),HasDerivAt (line S a) (direction S) v := @H16CutA.t277 _ca
@[simp] private theorem line_time : ∀ {α : Type} {β : Type} {γ : Type} {g : Filter β} {q : Filter γ} {w : β → Real} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} (S : Flags.Layout.Ray.Slice R w q) (a : γ),Eq (line S a (time S a)) (atPt S a) := @H16CutA.t278 _ca
end Hilbert16.Flags.Layout.Ray.Slice
namespace Hilbert16.Flags.Layout.Ray.Slice.Bounds
private theorem real_gap : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) i → Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) j → Filter.Eventually (fun (a : β) => Flags.PointRate (HSub.hSub (Flags.Layout.Ray.realFn R i a) (Flags.Layout.Ray.realFn R j a)) (Flags.Layout.Ray.height R a)) g := @H16CutA.t269 _ca
private theorem real_value : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Slice.Bounds (Flags.Layout.Ray.horizontal R) (2 : Nat) i → Flags.Layout.Ray.Smooth R → Filter.Eventually (fun (a : β) => Flags.PointRate (Flags.Layout.Ray.realFn R i a) (Flags.Layout.Ray.height R a)) g := @H16CutA.t270 _ca
end Hilbert16.Flags.Layout.Ray.Slice.Bounds
namespace Hilbert16.Flags.Layout.Ray.Smooth
private theorem D_bigO : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → LE.le j i → Asymptotics.IsBigO g (Flags.Layout.Ray.D R j) (Flags.Layout.Ray.D R i) := @H16CutA.t280 _ca
private theorem D_grows : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Filter.Tendsto (Flags.Layout.Ray.D R i) g Filter.atTop := @H16CutA.t281 _ca
private theorem adjacent_eight : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Ne i (0 : Fin (HAdd.hAdd n (1 : Nat))) → Filter.Eventually (fun (a : β) => LE.le (Flags.Layout.Ray.gapD R i a) (HMul.hMul (HMul.hMul (8 : Real) (Flags.Layout.Ray.G R i a)) (Flags.Layout.Ray.D R (Flags.Layout.prev i) a))) g := @H16CutA.t282 _ca
private theorem amplitude : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (HDiv.hDiv (Flags.Layout.Ray.Z R i (Prod.fst p)) (2 : Real)) (Norm.norm (Flags.sample (Flags.Layout.Ray.cZ R i) p))) (LE.le (Norm.norm (Flags.sample (Flags.Layout.Ray.cZ R i) p)) (HMul.hMul (2 : Real) (Flags.Layout.Ray.Z R i (Prod.fst p))))) (Flags.slab g w) := @H16CutA.t283 _ca
private theorem angular : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Flags.Layout.Ray.Angular R w i := @H16CutA.t285 _ca
private theorem child_taylor : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {w : β → Real} {r : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Flags.Layout.dep L r → Flags.Width g w (Flags.Layout.Ray.D R (Flags.Layout.child L r)) → Flags.Layout.Ray.Controlled R w (Flags.Layout.child L r) → (∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.dep L i → Flags.Jet (2 : Nat) (Flags.slab g w) Prod.snd (Flags.Layout.Ray.Slice.test (Flags.Layout.Ray.vertical R w) i) (1 : Prod β Real → Real) (1 : Prod β Real → Real)) → Filter.Eventually (fun (a : β) => Filter.EventuallyEq (nhds (0 : Real)) (fun (v : Real) => Complex.re (Flags.Layout.Ray.P R r a (Neg.neg v))) (Flags.realPart (Flags.Layout.Ray.P R r) a)) g → Filter.Eventually (fun (p : Prod β Real) => LE.le (abs (HSub.hSub (Complex.re (Flags.sample (Flags.Layout.Ray.P R r) p)) (Flags.Layout.Ray.F R r (Prod.fst p)))) (HMul.hMul (HPow.hPow (Flags.Layout.Ray.F R r (Prod.fst p)) (9 / 8 : Real)) (HPow.hPow (Prod.snd p) (2 : Nat)))) (Flags.slab g w) := @H16CutA.t286 _ca
private theorem correction_buffer : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (U : Real),Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → And (LT.lt (0 : Real) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (LE.le (Flags.Layout.Ray.margin R i U (Prod.fst p)) (Complex.re (Flags.sample (Flags.Layout.Ray.corr R i K) p)))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t287 _ca
private theorem dep_D_ratio : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Flags.Layout.dep L i → Filter.Tendsto (fun (a : β) => HDiv.hDiv (Flags.Layout.Ray.D R i a) (Flags.Layout.Ray.W R (Flags.Layout.child L i) a)) g (nhds (Flags.Layout.coeff L i (Flags.Layout.child L i))) := @H16CutA.t288 _ca
private theorem dep_dominant : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {r : Fin (HAdd.hAdd n (1 : Nat))} {M A : Real} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} {w : β → Real} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Layout.Fixed L M → LE.le M A → Flags.Layout.dep L r → ∀ (B U : Real),Flags.Width g w (Flags.Layout.Ray.D R (Flags.Layout.child L r)) → Flags.Layout.Ray.Controlled R w (Flags.Layout.child L r) → Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R (Flags.Layout.child L r) A K) p)) → LE.le (Neg.neg B) (Complex.re (Flags.sample (Flags.Layout.Ray.B R r) p)) → LE.le (HMul.hMul (HMul.hMul (16 : Real) (Real.cos (Flags.Layout.Ray.angle R (Flags.Layout.child L r) p))) (Flags.Layout.Ray.Z R (Flags.Layout.child L r) (Prod.fst p))) (HMul.hMul M (Complex.re (Flags.sample (Flags.Layout.Ray.P R r) p)))) (Flags.Layout.Ray.sector R w (Flags.Layout.child L r)) := @H16CutA.t289 _ca
private theorem dep_remainder : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Flags.Layout.dep L i → (∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LT.lt j i → Flags.Layout.Ray.Rates R j) → Asymptotics.IsLittleO g (HSub.hSub (Flags.Layout.Ray.D R i) (HSMul.hSMul (Flags.Layout.coeff L i (Flags.Layout.child L i)) (Flags.Layout.Ray.W R (Flags.Layout.child L i)))) (Flags.Layout.Ray.W R (Flags.Layout.child L i)) := @H16CutA.t290 _ca
private theorem later_sum_nonneg : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => LE.le (0 : Real) (Finset.sum (Finset.Iio i) fun (j : Fin (HAdd.hAdd n (1 : Nat))) => Flags.Layout.Ray.realZ R j p)) (Flags.Layout.Ray.sector R w i) := @H16CutA.t291 _ca
private theorem nesting : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Tendsto (fun (p : Prod β Real) => HMul.hMul (Flags.Layout.Ray.D R j (Prod.fst p)) (Real.cos (Flags.Layout.Ray.angle R j p))) (Flags.Layout.Ray.sector R w i) Filter.atTop := @H16CutA.t292 _ca
private theorem no_poles : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => ∀ (j : Fin (HAdd.hAdd n (1 : Nat))),LE.le j i → Flags.Layout.capped L j → Ne (Flags.Layout.denominator L (Flags.Layout.Ray.anchor R (Prod.fst p)) (Flags.Layout.Ray.test R (Prod.fst p)) j (Flags.point (Flags.Layout.Ray.height R (Prod.fst p)) (Prod.snd p))) (0 : Complex)) (Flags.slab g w) := @H16CutA.t293 _ca
private theorem rate_order : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i j : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → LE.le j i → Filter.EventuallyLE g (Flags.Layout.Ray.D R j) (Flags.Layout.Ray.D R i) := @H16CutA.t294 _ca
private theorem rates : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → ∀ (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Layout.Ray.Rates R i := @H16CutA.t295 _ca
private theorem realZ_bounds : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (HMul.hMul (HDiv.hDiv (Flags.Layout.Ray.Z R i (Prod.fst p)) (2 : Real)) (Real.cos (Flags.Layout.Ray.angle R i p))) (Flags.Layout.Ray.realZ R i p)) (LE.le (Flags.Layout.Ray.realZ R i p) (HMul.hMul (HMul.hMul (2 : Real) (Flags.Layout.Ray.Z R i (Prod.fst p))) (Real.cos (Flags.Layout.Ray.angle R i p))))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t296 _ca
private theorem relative_phase : ∀ {β : Type} {g : Filter β} {w : β → Real} {α : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i j : Fin (HAdd.hAdd n (1 : Nat))} {R : Flags.Layout.Ray L g},Flags.Layout.Ray.Smooth R → LT.lt j i → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → Filter.Eventually (fun (p : Prod β Real) => Flags.PhaseComparison (Flags.Layout.Ray.angle R i p) (Flags.Layout.Ray.angle R j p) (Flags.Layout.Ray.D R i (Prod.fst p)) (Flags.Layout.Ray.D R j (Prod.fst p))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t297 _ca
private theorem side_inside : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {ε : Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → LT.lt (0 : Real) ε → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (A : Real),Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),LE.le (2 : Real) K → And (LT.lt (0 : Real) (HDiv.hDiv (Flags.Layout.Ray.realZ R i p) (2 : Real))) (LE.le (HDiv.hDiv (Flags.Layout.Ray.realZ R i p) (2 : Real)) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p)))) (Flags.Layout.Ray.inside R w i ε) := @H16CutA.t299 _ca
private theorem side_interval : ∀ {α : Type} {β : Type} {l : Filter α} [Filter.NeBot l] {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {R : Flags.Layout.Ray L g} {i : Fin (HAdd.hAdd n (1 : Nat))},Flags.Layout.Ray.Smooth R → Flags.Layout.Ray.Controlled R (Flags.Layout.Ray.strip R i (2 : Real)) i → ∀ {A : Real},LE.le (0 : Real) A → ∀ (U : Real),Filter.Eventually (fun (a : β) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → Flags.SideInterval (Flags.Layout.Ray.phaseFn R i a) (Flags.Layout.Ray.profile R i A K a) (Flags.Layout.Ray.D R i a) (Flags.Layout.Ray.W R i a)) g := @H16CutA.t300 _ca
private theorem side_margin : ∀ {α : Type} {β : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {g : Filter β} {i : Fin (HAdd.hAdd n (1 : Nat))} {w : β → Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → Flags.Width g w (Flags.Layout.Ray.D R i) → Flags.Layout.Ray.Controlled R w i → ∀ (U V : Real),Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → ∀ (K' : Real),Membership.mem (Icc K V) K' → ∀ (A A' : Real),LE.le A' A → LE.le (HAdd.hAdd (HMul.hMul (HDiv.hDiv (HSub.hSub K' K) (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) (HSub.hSub K' K)))) (Flags.Layout.Ray.margin R i U (Prod.fst p))) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A K) p))) (Complex.re (Flags.sample (Flags.Layout.Ray.side R i A' K') p))) (Flags.Layout.Ray.sector R w i) := @H16CutA.t301 _ca
private theorem side_poly : ∀ {α : Type} {β : Type} {l : Filter α} {g : Filter β} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {j : Fin (HAdd.hAdd n (1 : Nat))} {A U : Real} {N : Nat} [Filter.NeBot l] {R : Flags.Layout.Ray L g} {w : β → Real},Flags.Layout.Ray.Smooth R → LE.le (0 : Real) A → LT.lt (HAdd.hAdd U (1 : Real)) (Nat.cast N) → Flags.Width g w (Flags.Layout.Ray.D R j) → Flags.Layout.Ray.Controlled R w j → Filter.Eventually (fun (p : Prod β Real) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → And (LE.le (Complex.re (Flags.sample (Flags.Layout.Ray.side R j A K) p)) (Flags.Layout.Ray.realZ R j p)) (LE.le (0 : Real) (Complex.re (Flags.sample (Flags.Layout.Ray.side R j A K) p)) → LE.le (1 : Real) (HMul.hMul (HMul.hMul (2 : Real) (Real.cos (Flags.Layout.Ray.angle R j p))) (HPow.hPow (Flags.Layout.Ray.F R j (Prod.fst p)) N)))) (Flags.Layout.Ray.sector R w j) := @H16CutA.t302 _ca
private theorem side_segment : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {i : Fin (HAdd.hAdd n (1 : Nat))} {ε A C : Real} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → LT.lt (HDiv.hDiv Real.pi (2 : Real)) C → Flags.Layout.Ray.Controlled R (Flags.Layout.Ray.strip R i C) i → LT.lt (0 : Real) ε → LE.le (0 : Real) A → ∀ (U : Real),Filter.Eventually (fun (a : β) => ∀ (K : Real),Membership.mem (Icc (2 : Real) U) K → Flags.SideSegment (Flags.Layout.Ray.phaseFn R i a) (Flags.Layout.Ray.profile R i A K a) C (Flags.Layout.Ray.D R i a) ε) g := @H16CutA.t303 _ca
private theorem width : ∀ {α : Type} {β : Type} {g : Filter β} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {R : Flags.Layout.Ray L g} [Filter.NeBot l],Flags.Layout.Ray.Smooth R → ∀ (C : Real) (i : Fin (HAdd.hAdd n (1 : Nat))),Flags.Width g (fun (a : β) => HDiv.hDiv C (Flags.Layout.Ray.D R i a)) (Flags.Layout.Ray.D R i) := @H16CutA.t304 _ca
end Hilbert16.Flags.Layout.Ray.Smooth
namespace Hilbert16.Flags.Layout.Request
private theorem comparisons : ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {n : Nat} {L : Flags.Layout f l n} {M K A C U ε J c ρ R q Y : Real} {N : Nat},Flags.Layout.Request M C U ε J K N → LT.lt (0 : Real) M → LT.lt (0 : Real) c → LT.lt (0 : Real) ρ → LE.le (0 : Real) R → LT.lt (0 : Real) q → LE.le (0 : Real) Y → Exists fun (T : Real) => And (LE.le ε (HMul.hMul (HMul.hMul (2 : Real) c) T)) (∀ {a : α} {b : Fin (HAdd.hAdd n (1 : Nat)) → Complex → Complex} {i : Fin (HAdd.hAdd n (1 : Nat))} {B : Real},Flags.Layout.Along L a b M A B C U ε N i T → Flags.Layout.Comparisons L a b M K A B C U ε J c ρ R q Y i) := @H16CutA.t314 _ca
end Hilbert16.Flags.Layout.Request
namespace Hilbert16.Flags.PointRate
private theorem grows : ∀ {F : Real → Real} {A : Real},(∀ (u : Real),LE.le A u → Flags.PointRate F u) → Filter.Tendsto F Filter.atTop Filter.atTop := @H16CutA.t362 _ca
end Hilbert16.Flags.PointRate
namespace Hilbert16.Flags.SideSegment
private theorem sign : ∀ {θ S : Real → Real} {C D ε : Real},Flags.SideSegment θ S C D ε → ∀ {t : Real},Membership.mem (Icc (0 : Real) (HDiv.hDiv (Min.min C (2 : Real)) D)) t → And (Iff (LT.lt (0 : Real) (S t)) (LT.lt t (Flags.sideHeight S))) (Iff (LT.lt (S t) (0 : Real)) (LT.lt (Flags.sideHeight S) t)) := @H16CutA.t383 _ca
end Hilbert16.Flags.SideSegment
namespace Hilbert16.Flags.Vertical
private theorem exp_order : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β},Flags.Vertical g w F x d → Flags.Width g w d → Asymptotics.IsBigO (Flags.slab g w) (fun (p : Prod β Real) => Complex.exp (Flags.sample F p)) fun (p : Prod β Real) => Real.exp (x (Prod.fst p)) := @H16CutA.t393 _ca
private theorem norm_bounds : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β},Flags.Vertical g w F x d → Filter.Tendsto x g Filter.atTop → Flags.Width g w d → ∀ (M : Real),Filter.Eventually (fun (p : Prod β Real) => And (LE.le M (Complex.re (Flags.sample F p))) (And (LE.le (HDiv.hDiv (x (Prod.fst p)) (2 : Real)) (Norm.norm (Flags.sample F p))) (LE.le (Norm.norm (Flags.sample F p)) (HMul.hMul (2 : Real) (x (Prod.fst p)))))) (Flags.slab g w) := @H16CutA.t394 _ca
private theorem normalized : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real},Flags.Vertical g w F x d → Filter.Tendsto (fun (p : Prod β Real) => HDiv.hDiv (Flags.slope F p) (Flags.base d p)) (Flags.slab g w) (nhds Complex.I) := @H16CutA.t395 _ca
private theorem phase_size : ∀ {β : Type} {g : Filter β} {w x d : β → Real} {F : Flags.VPath β},Flags.Vertical g w F x d → Filter.Eventually (fun (p : Prod β Real) => And (LE.le (0 : Real) (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p)))) (And (LE.le (HDiv.hDiv (HMul.hMul (abs (Prod.snd p)) (d (Prod.fst p))) (2 : Real)) (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p)))) (LE.le (Flags.signed (Prod.snd p) (Complex.im (Flags.sample F p))) (HMul.hMul (2 : Real) (HMul.hMul (abs (Prod.snd p)) (d (Prod.fst p))))))) (Flags.slab g w) := @H16CutA.t396 _ca
private theorem real_error : ∀ {β : Type} {g : Filter β} {w : β → Real} {F : Flags.VPath β} {x d : β → Real},Flags.Vertical g w F x d → (Asymptotics.IsBigO g (HMul.hMul w d) fun (x : β) => (1 : Real)) → Filter.Tendsto (fun (p : Prod β Real) => HSub.hSub (Complex.re (Flags.sample F p)) (x (Prod.fst p))) (Flags.slab g w) (nhds (0 : Real)) := @H16CutA.t398 _ca
end Hilbert16.Flags.Vertical
namespace Hilbert16.Flags.Width
private theorem mono : ∀ {β : Type} {g : Filter β} {w d e : β → Real},Flags.Width g w d → Asymptotics.IsBigO g e d → Flags.Width g w e := @H16CutA.t399 _ca
end Hilbert16.Flags.Width
namespace Hilbert16.Gluing
private theorem dbar_add : ∀ {f g : Complex → Complex} {z : Complex},DifferentiableAt Real f z → DifferentiableAt Real g z → Eq (CauchyGreen.dbar (fun (v : Complex) => HAdd.hAdd (f v) (g v)) z) (HAdd.hAdd (CauchyGreen.dbar f z) (CauchyGreen.dbar g z)) := @H16CutA.t430 _ca
private theorem dbar_congr : ∀ {f g : Complex → Complex} {z : Complex},Filter.EventuallyEq (nhds z) f g → Eq (CauchyGreen.dbar f z) (CauchyGreen.dbar g z) := @H16CutA.t431 _ca
private theorem dbar_exp : ∀ {f : Complex → Complex} {z : Complex},DifferentiableAt Real f z → Eq (CauchyGreen.dbar (fun (v : Complex) => Complex.exp (f v)) z) (HMul.hMul (Complex.exp (f z)) (CauchyGreen.dbar f z)) := @H16CutA.t432 _ca
end Hilbert16.Gluing
namespace Hilbert16.Flags.Exponent
private theorem inj {n : ℕ} {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) : x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]
end Hilbert16.Flags.Exponent
end
section -- module Hilbert16.Flags.Differentiate.Iterate
noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}
public structure TargetTree (L : Layout f l n) (M : ℝ) (y : ι→ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (J : Set (ι→ℂ)) (D : Tree n (ι→ℂ) q) (h : q ≤ n+1) : Prop where
  legal : D.Legal J
  border : L.BorderTree y bg D h
  frozen : L.FrozenTree M y bg D h
variable [l.NeBot] (hc : L.FreezeContext M y bg) (hJ : J ∈ 𝓝 (lift y))
include hc hJ
theorem NearTree.targetTree {k : ℕ} (hd : L.NearTree bg J D h) (hs : L.SideTree bg J D h)
    (hf : L.FreezingSinceTree k A bg J D h) (ha : A ≤ M) : L.TargetTree M y bg J D h :=
  ⟨hd.legal,hd.borderTree hs hJ hc,hf.frozenTree hJ hc ha⟩
theorem BuiltAtoms.targetTree (hd : BuiltAtoms h J D) : L.TargetTree M y bg J D h :=
  ⟨hd.legal,hd.border hc hJ,hd.frozen hc hJ⟩
namespace TargetTree
omit hJ in
theorem product (hd : L.TargetTree M y bg J D h) (he : L.TargetTree M y bg J E h) :
    L.TargetTree M y bg J (D.product E) h :=
  ⟨hd.legal.product he.legal,hd.border.product he.border hd.legal he.legal hc,hd.frozen.product hc he.frozen⟩
omit hJ in
theorem sum {I : Type} (s : Finset I) {D : I → Tree n (ι→ℂ) q} (hd : ∀ i ∈ s,L.TargetTree M y bg J (D i) h) :
    L.TargetTree M y bg J (Tree.sum s D) h :=
  ⟨Tree.legal_sum s (fun i hi => (hd i hi).legal),BorderTree.sum s (fun i hi => (hd i hi).legal)
    (fun i hi => (hd i hi).border),FrozenTree.sum hc s (fun i hi => (hd i hi).frozen)⟩
omit hJ in
theorem plus (hd : L.TargetTree M y bg J D h) (he : L.TargetTree M y bg J E h) :
    L.TargetTree M y bg J (D.plus E) h := by
  unfold Tree.plus
  apply sum hc
  intro j _;cases j <;> assumption
variable (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J)
include hg
theorem differentiate (hd : L.TargetTree M y bg J D h) (v : ι→ℂ) :
    L.TargetTree M y bg J (L.differentiatedTree bg (0,v) D h) h :=
  ⟨L.differentiatedTree_legal bg (0,v) h hg hd.legal,hd.border.differentiate hc hJ hg hd.legal hd.frozen v,
    hd.frozen.differentiate hc hJ hg (0,v)⟩
theorem partialTree [DecidableEq ι] (hd : L.TargetTree M y bg J D h) (u : List ι) :
    L.TargetTree M y bg J (L.partialTree bg D h u) h := by
  induction u with
  | nil => exact hd
  | cons i u ih => exact ih.differentiate hc hJ hg (Pi.single i 1)
end TargetTree
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Differentiate.Iterate
section -- module Hilbert16.Flags.Segment.Drift
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable {U : L.TargetFamily m B (Y:=ι → ℂ)} {K : Set (ι→ℂ)}
  [l.NeBot] (h : P.Shift U d) (S : P.Attains bg K)
include h S
theorem Shift.margin_close (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) :
    Tendsto (fun x => U.margin i x - P.margin i x) m (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (h.cost S hw)
  filter_upwards [h.speed i,((S.forward_bounds hw).grows i).eventually_ge_atTop 0] with x hs hx
  change ‖U.speed i x*Real.cos (U.path i x).im-P.speed i x*Real.cos (P.path i x).im‖ ≤ _
  rw [hs,← mul_sub,norm_mul,Real.norm_of_nonneg hx,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (Complex.abs_im_le_norm (U.path i x - P.path i x))) hx
theorem Shift.cuff_cover {ε : ℝ} (he : 0 < ε)
    (hw : ∀ᶠ x in m,P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε) :
    ∀ᶠ x in m,U.place x ∈ L.goodCollar (U.anchor x) (U.background x) i (4/5*ε) ∨
      U.place x ∈ L.goodCollar (U.anchor x) (U.background x) i (5/4*ε) := by
  have hw' : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2 := hw.mono fun _ h => h.1
  have hh := (h.margin_close S hw').abs
  rw [abs_zero] at hh
  have hp : 0 < ε/20 := by positivity
  filter_upwards [hw,h.speed i,(h.cost S hw').eventually_le_const hp,hh.eventually_le_const hp,
    ((S.forward_bounds hw').grows i).eventually_gt_atTop 0] with x hx hs hu hh hv
  have hm : 2/3*ε ≤ P.margin i x := hx.2.2.1
  have hb : |(U.place x).im| * U.speed i x ≤ 2 := by rw [hs,h.place];exact hx.1
  have hh' : |U.margin i x - P.margin i x| ≤ |P.margin i x|/10 := by
    linarith [le_abs_self (P.margin i x)]
  have ha : |(U.path i x).im| ≤ Real.pi/2 :=
    (phase_survives hv (t:=0) le_rfl hx.2.1 (show 0+ε/20 ≤ P.margin i x by linarith) hu).1
  rcases split_cuff he hm hx.2.2.2 hh' with hl|hr
  · exact .inl ⟨hb,ha,hl⟩
  exact .inr ⟨hb,ha,hr⟩
theorem Shift.joints (i : Fin (n+1)) : P.joint i ≤ U.joint i := by
  intro s hs
  apply eventually_bind.mpr
  have hh := eventually_bind.mp hs
  filter_upwards [self_mem_nhdsWithin,(scale_width (by norm_num : (0:ℝ)<4/5)).eventually hh,
    (scale_width (by norm_num : (0:ℝ)<5/4)).eventually hh] with ε he h₁ h₂
  have ht : Tendsto id (P.cuff i ε) m := tendsto_id.mono_left inf_le_left
  have hw := (h.reindex ht).cuff_cover (S.reindex ht) he (i:=i)
    (eventually_inf_principal.mpr (.of_forall fun _ h => h))
  filter_upwards [hw,ht.eventually (eventually_inf_principal.mp h₁),ht.eventually (eventually_inf_principal.mp h₂)]
    with x hx h₁ h₂ using hx.elim h₁ h₂
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Drift
section -- module Hilbert16.Flags.Segment.Origin
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
public def Origin (T : L.Moving m A B U p drift) (i : Fin (n+1))
    (P : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)) :=
    ∀ᶠ x in T.points 0 (T.zone i),P.anchor x = T.a x.1 ∧ P.background x = T.b x.1 ∧ P.place x = x.2
variable (h : T.Origin i P)
include h
omit [Fintype ι] in
lemma Origin.zone : ∀ᶠ x in (T.points 0 (T.zone i)),P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B U i := by
  filter_upwards [h,T.here 0 (T.zone i),
    (T.val_large i 0 (T.zone i)).eventually_ge_atTop (max (2*U) (Real.exp 2)+1)] with x hx ht hv
  rw [hx.1,hx.2.1,hx.2.2]
  have hb := (T.D x.1).zone_sector i ht.1
  refine ⟨hb,?_⟩
  obtain ⟨t,hr,hy⟩ := ((T.D x.1).motion i).buffer _ ht.1
  let z := L.path (T.a x.1) (T.b x.1) i x.2
  have he : |z.re - T.val i x| ≤ 1 := ((T.D x.1).strip _ _ hb).real_error
  have hg : max (2*U) (Real.exp 2) ≤ z.re := by linarith [(abs_le.mp he).1]
  have hz := (Real.exp_pos _).trans_le ((le_max_right _ _).trans hg)
  have hn := (hg.trans (le_abs_self _)).trans (Complex.abs_re_le_norm z)
  have hu := (le_max_left _ _).trans hn
  have hl := (le_max_right _ _).trans hn
  have hs := correction_compare hz hb.2.2 hr.1 hr.2 hu
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hl)).mpr hl)
  have hp : 0 ≤ (correction U z).re :=
    le_trans (by positivity) (correction_lower hz hb.2.2 (hr.1.trans hr.2) hu)
  have hc : (correction U z).re ≤ (correction t z).re := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+(U-t) by linarith [hr.2])
    exact (mul_le_mul_of_nonneg_right (by linarith [hr.2]) hp).trans hs
  exact hy.trans (sub_le_sub_left hc _)
omit [Fintype ι] in
lemma Origin.joint [m.NeBot] : T.narrow i 0 ≤ P.joint i := by
  intro s hs
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),s ∈ T.points 0 (T.collar i ε)
  filter_upwards [TestPath.small_parameters one_pos,eventually_bind.mp hs] with ε he hs
  have ht := T.collar_zone i 0 he
  have hw := (eventually_inf_principal.mp hs).filter_mono ht
  filter_upwards [hw,h.filter_mono ht,T.here 0 (T.collar i ε)] with x hx hh ht
  apply hx
  rw [hh.1,hh.2.1,hh.2.2]
  exact ht.1
omit [Fintype ι] in
lemma Origin.flank : Tendsto (P.margin i) (T.flank i 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨ε,he,?_⟩
  filter_upwards [h,T.here 0 (T.zone i)] with x hx ht hu
  have hb := (T.D x.1).zone_sector i ht.1
  have hv : 0 ≤ (T.D x.1).margin i x.2 :=
    mul_nonneg ((T.D x.1).rate_pos _ hb.1).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hb.2.2))
  change dist (P.margin i x) 0 < ε
  rw [TargetFamily.margin,hx.1,hx.2.1,hx.2.2]
  change dist ((T.D x.1).margin i x.2) 0 < ε
  rwa [dist_zero_right,Real.norm_of_nonneg hv]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.Origin
section -- module Hilbert16.Flags.Segment.Compress
noncomputable section
open Set Filter Function Topology Complex
namespace Hilbert16.Flags.Gaussian.Request
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {C : ℝ} {y : ι → ℝ}
theorem Receding.compress {Q : β → Request ι (d+1)} (h : Receding Q y C m) :
    Receding (Request.drop ∘ Q) y 2 m := by
  refine ⟨h.value,h.drop.jets,h.height,?_⟩
  have hu := h.jets.norm
  have hv := h.height.abs.const_mul C
  rw [norm_zero] at hu
  rw [abs_zero,mul_zero] at hv
  filter_upwards [h.accurate,hu.eventually_le_const one_pos,hv.eventually_le_const one_pos] with x hx hj hv
  change ‖(Q x).target-(Q x).drop.taylor‖ ≤ 2*|(Q x).place.im|^(d+3)
  have ht : ‖(Q x).target-(Q x).taylor‖ ≤ |(Q x).place.im|^(d+3) := by
    refine hx.trans ?_
    rw [show d+1+3=(d+3)+1 by omega,pow_succ',← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hv
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht ((Q x).drop_bound hj))
end Hilbert16.Flags.Gaussian.Request
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
    {L : Layout f l n} {B C : ℝ} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
theorem TargetJets.cubic (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m) (hd : 2 ≤ d) :
    ∃ R : β → Gaussian.Request ι 1,P.TargetJets bg R ∧ Gaussian.Request.Receding R y 2 m := by
  induction d generalizing C with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl|hk
    · exact ⟨_,h.drop one_pos,ht.compress⟩
    exact ih (h.drop (by omega)) ht.compress hk
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Compress
section -- module Hilbert16.Flags.Segment.Fence
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable (P) (i : Fin (n+1))
public def fence (p A : ℝ) :=
  m ⊓ 𝓟 {x | P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
    ∀ j < i,0 ≤ height j (P.point x)} ⊓ comap (P.margin i) (𝓝 0)
omit [Fintype ι] in
lemma wall_antitone {x : β} (h : ∀ j < i,0 ≤ height j (P.point x)) (p : ℝ) :
    Antitone (fun A => (P.wall i p A x).re) := by
  intro u v huv
  simp only [wall_eq,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  have he : 0 ≤ ∑ j ∈ Finset.Iio i,((P.point x).1 j).re :=
    Finset.sum_nonneg fun j hj => h j (Finset.mem_Iio.mp hj)
  exact sub_le_sub_right (sub_le_sub_left (mul_le_mul_of_nonneg_right huv he) _) _
omit [Fintype ι] in
theorem fences (p : ℝ) : (atTop : Filter ℝ).bind (P.fence i p) ≤ P.rim i p := by
  refine le_inf (le_inf ?_ (le_iInf fun A => ?_)) ?_
  · intro s hs
    exact eventually_bind.mpr (.of_forall fun u => (show P.fence i p u ≤ m from inf_le_left.trans inf_le_left) hs)
  · apply le_principal_iff.mpr
    apply eventually_bind.mpr
    filter_upwards [eventually_ge_atTop A] with u hu
    have he : ∀ᶠ x in P.fence i p u,P.place x ∈ L.targetZone (P.anchor x) (P.background x) u B p i ∧
        ∀ j < i,0 ≤ height j (P.point x) := le_principal_iff.mp (inf_le_left.trans inf_le_right)
    exact he.mono fun x hx => ⟨hx.1.1,hx.1.2.trans (P.wall_antitone i hx.2 p hu)⟩
  intro s hs
  exact eventually_bind.mpr (.of_forall fun u => (show P.fence i p u ≤ comap (P.margin i) (𝓝 0) from inf_le_right) hs)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Fence
section -- module Hilbert16.Flags.Segment.Universal
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {L : Layout f l n} {B A p C : ℝ}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
public structure SceneData (α ι : Type) (n : ℕ) where
  anchor : α
  place : ℂ
  ord : ι → ℂ
  background : Fin (n+1) → ℂ → ℂ
  req : Gaussian.Request ι 1
public def capture (P : L.TargetFamily m B (Y:=ι → ℂ)) (R : β → Gaussian.Request ι 1) (x : β) : SceneData α ι n :=
  ⟨P.anchor x,P.place x,P.ord x,P.background x,R x⟩
variable (L B y bg)
public def collected : Filter (SceneData α ι n) where
  sets := {s | ∀ {β : Type} {m : Filter β} (P : L.TargetFamily m B (Y:=ι → ℂ)) {R : β → Gaussian.Request ι 1},
    P.TargetJets bg R → Gaussian.Request.Receding R y 2 m → ∀ᶠ x in m,P.capture R x ∈ s}
  univ_sets := @fun _ _ _ _ _ _ => univ_mem
  sets_of_superset := @fun _ _ h he _ _ P _ hP ht => (h P hP ht).mono fun _ hx => he hx
  inter_sets := @fun _ _ h he _ _ P _ hP ht => (h P hP ht).and (he P hP ht)
public def allScenes : L.TargetFamily (collected L B y bg ⊓ comap SceneData.anchor l) B (Y:=ι → ℂ) where
  anchor := SceneData.anchor
  far := .inl (tendsto_comap.mono_left inf_le_right)
  place := SceneData.place
  lower := by
    apply Eventually.filter_mono inf_le_left
    intro β m P R h ht
    exact P.lower
  ord := SceneData.ord
  background := SceneData.background
lemma collected_recedes : Gaussian.Request.Receding SceneData.req y 2 (collected L B y bg) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs β m P R h ht;exact ht.value.eventually hs
  · intro s hs β m P R h ht;exact ht.jets.eventually hs
  · intro s hs β m P R h ht;exact ht.height.eventually hs
  intro β m P R h ht;exact ht.accurate
lemma allScenes_recedes : Gaussian.Request.Receding SceneData.req y 2 (collected L B y bg ⊓ comap SceneData.anchor l) :=
  let h := collected_recedes L B y bg
  ⟨h.value.mono_left inf_le_left,h.jets.mono_left inf_le_left,h.height.mono_left inf_le_left,Eventually.filter_mono inf_le_left h.accurate⟩
lemma allScenes_jets : (allScenes L B y bg).TargetJets bg SceneData.req := by
  refine ⟨one_pos,?_,?_,?_⟩
  all_goals apply Eventually.filter_mono inf_le_left
  · intro β m P R h ht;exact h.place
  · intro β m P R h ht;exact h.target
  intro β m P R h ht
  filter_upwards [h.reach] with x hx
  exact ⟨hx.target,hx.center,hx.speed⟩
variable {L B y bg}
theorem TargetJets.collect {R : β → Gaussian.Request ι 1} (h : P.TargetJets bg R)
    (ht : Gaussian.Request.Receding R y 2 m) : Tendsto (P.capture R) m (collected L B y bg) :=
  fun _ hs => hs P h ht
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Universal
section -- module Hilbert16.Flags.Segment.Threshold
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
variable (L B y bg)
public def rawFence (i : Fin (n+1)) (p A : ℝ) : Filter (SceneData α ι n) :=
  let P := allScenes L B y bg
  collected L B y bg ⊓ 𝓟 {x | P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
    ∀ j < i,0 ≤ height j (P.point x)} ⊓ comap (P.margin i) (𝓝 0)
lemma allScenes_fence (i : Fin (n+1)) (p A : ℝ) :
    (allScenes L B y bg).fence i p A = rawFence B L y bg i p A ⊓ comap SceneData.anchor l := by
  dsimp only [fence,rawFence]
  ac_rfl
variable {L B y bg}
theorem TargetJets.fence_collect {R : β → Gaussian.Request ι 1} (h : P.TargetJets bg R)
    (ht : Gaussian.Request.Receding R y 2 m) (i : Fin (n+1)) (p A : ℝ) :
    Tendsto (P.capture R) (P.fence i p A) (rawFence B L y bg i p A) := by
  refine le_inf (le_inf ?_ ?_) ?_
  · exact (h.collect ht).mono_left (inf_le_left.trans inf_le_left)
  · exact le_principal_iff.mpr (show ∀ᶠ x in P.fence i p A,
      P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
        ∀ j < i,0 ≤ height j (P.point x) from le_principal_iff.mp (inf_le_left.trans inf_le_right))
  apply map_le_iff_le_comap.mp
  rw [map_map]
  exact (show Tendsto (P.margin i) (P.fence i p A) _ from tendsto_comap.mono_left inf_le_right)
theorem uniform_fences {s : Set (Point n (ι→ℂ))} (he : s ∈ L.sampleBorder y bg i true)
    (B : ℝ) (hp : 2 ≤ p) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {d : ℕ} {C : ℝ}
      (P : L.TargetFamily m B (Y:=ι→ℂ)) {Q : β → Gaussian.Request ι d},
      (∀ᶠ x in m,P.anchor x ∈ S) → P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ d →
        ∀ᶠ x in P.fence i p A,P.point x ∈ s := by
  let U := allScenes L B y bg
  have hr : ∀ᶠ x in U.rim i p,U.point x ∈ s :=
    ((allScenes_jets L B y bg).arrives_border (allScenes_recedes L B y bg) hp i true).eventually he
  filter_upwards [eventually_bind.mp (hr.filter_mono (U.fences i p))] with A hA
  rw [allScenes_fence] at hA
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_inf_iff.mp hA
  obtain ⟨S,hS,hSW⟩ := mem_comap.mp hW
  refine ⟨S,hS,fun {β} {m} {d} {C} P {Q} ha h ht hd => ?_⟩
  obtain ⟨R,hR,hd⟩ := h.cubic ht hd
  have h₀ : P.fence i p A ≤ m := inf_le_left.trans inf_le_left
  filter_upwards [(hR.fence_collect hd i p A).eventually hV,ha.filter_mono h₀] with x hv ha
  have hw : P.capture R x ∈ W := hSW ha
  have hu : P.capture R x ∈ V ∩ W := ⟨hv,hw⟩
  rwa [← hVW] at hu
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Segment.Threshold
section -- module Hilbert16.Flags.Zone.Disc
noncomputable section
open Function Filter Set Topology Asymptotics Metric
namespace Hilbert16.Flags
variable {B : ℝ} {F : ℝ → ℝ}
lemma PointRate.reciprocal {s : ℝ} (h : PointRate F s) :
    DifferentiableAt ℝ (deriv F)⁻¹ s ∧ ‖deriv (deriv F)⁻¹ s‖ ≤ 4 := by
  have hp : 0 < deriv F s := by linarith [h.large,h.lower]
  have ht := h.second.inv hp.ne'
  refine ⟨ht.differentiableAt,?_⟩
  rw [ht.deriv,norm_div,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _),div_le_iff₀ (sq_pos_of_pos hp)]
  have ha := h.acceleration.trans (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ F s by linarith [h.large]) (show (9/8:ℝ) ≤ 2 by norm_num))
  rw [Real.rpow_two] at ha
  nlinarith [h.large,h.lower]
lemma PointRate.reciprocal_lip (h : ∀ u ≥ B,PointRate F u) {s t : ℝ} (hs : B ≤ s) (ht : B ≤ t) :
    |(deriv F t)⁻¹ - (deriv F s)⁻¹| ≤ 4*|t-s| :=
  (convex_Ici B).norm_image_sub_le_of_norm_deriv_le (fun _ h' => (h _ h').reciprocal.1)
    (fun _ h' => (h _ h').reciprocal.2) hs ht
lemma PointRate.double (h : ∀ u ≥ B,PointRate F u) {s t : ℝ}
    (hs : B ≤ s) (ht : B ≤ t) (he : |t-s| ≤ (deriv F s)⁻¹/8) : deriv F t ≤ 2*deriv F s := by
  have hp : 0 < deriv F s := by linarith [(h s hs).large,(h s hs).lower]
  have hq : 0 < deriv F t := by linarith [(h t ht).large,(h t ht).lower]
  have hu := neg_le_of_abs_le (PointRate.reciprocal_lip h hs ht)
  have hv : (2*deriv F s)⁻¹ ≤ (deriv F t)⁻¹ := by
    rw [mul_inv_rev]
    linarith
  exact (inv_le_inv₀ (mul_pos zero_lt_two hp) hq).mp hv
namespace Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {z w : ℂ}
lemma disc_strip (hh : ∀ u ≥ -(B+1),PointRate (L.realPath a b i) u)
    (hl : -B ≤ z.re) (hw : |z.im| * L.rate a b i z.re ≤ 2)
    (hd : w ∈ closedBall z ((L.rate a b i z.re)⁻¹/8)) :
    w ∈ L.angularStrip a b i (B+1) 6 ∧ L.rate a b i w.re ≤ 2*L.rate a b i z.re := by
  have hs : -(B+1) ≤ z.re := by linarith
  have hp : 1 ≤ L.rate a b i z.re := by
    change 1 ≤ deriv _ _
    linarith [(hh _ hs).lower,(hh _ hs).large]
  rw [mem_closedBall,dist_eq_norm] at hd
  have he := (Complex.abs_re_le_norm (w-z)).trans hd
  rw [Complex.sub_re] at he
  have ht : -(B+1) ≤ w.re := by linarith [neg_le_of_abs_le he,inv_le_one_of_one_le₀ hp]
  have hq : 0 < L.rate a b i w.re := by
    change 0 < deriv _ _
    linarith [(hh _ ht).lower,(hh _ ht).large]
  have hu : L.rate a b i w.re ≤ 2*L.rate a b i z.re := PointRate.double hh hs ht he
  refine ⟨⟨ht,(le_div_iff₀ hq).mpr ?_⟩,hu⟩
  have hx := (abs_sub_abs_le_abs_sub w.im z.im).trans ((Complex.abs_im_le_norm (w-z)).trans hd)
  have hy := mul_le_mul_of_nonneg_right hx (zero_le_one.trans hp)
  nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg w.im),
    inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hp))]
lemma disc_step {K : ℝ}
    (hh : ∀ u ≥ -(B+1),PointRate (L.realPath a b i) u)
    (hv : ∀ s ∈ L.angularStrip a b i (B+1) 6,
      Estimate (L.path a b i) s (L.realPath a b i s.re) (L.rate a b i s.re) 1 K 1)
    (hl : -B ≤ z.re) (hw : |z.im| * L.rate a b i z.re ≤ 2)
    (hd : ‖w-z‖ * L.rate a b i z.re ≤ 1/8) :
    ‖L.path a b i w-L.path a b i z‖ ≤ 4*(L.rate a b i z.re * ‖w-z‖) := by
  let D := L.rate a b i z.re
  have hs : -(B+1) ≤ z.re := by linarith
  have hp : 0 < D := by change 0 < deriv _ _; linarith [(hh _ hs).large,(hh _ hs).lower]
  let W := closedBall z (D⁻¹/8)
  have hw' : w ∈ W := by
    unfold W
    rw [mem_closedBall,dist_eq_norm,show D⁻¹/8 = (1/8)/D by ring,le_div_iff₀ hp]
    exact hd
  have ha : ∀ v ∈ W,DifferentiableAt ℂ (L.path a b i) v ∧ ‖deriv (L.path a b i) v‖ ≤ 4*D := by
    intro v he
    obtain ⟨hu,hr⟩ := L.disc_strip hh hl hw he
    have hs := hv v hu
    refine ⟨hs.analytic.differentiableAt,?_⟩
    have hn := norm_sub_norm_le (deriv (L.path a b i) v) (L.rate a b i v.re:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ L.rate a b i v.re by linarith [hs.large,hs.speed])] at hn
    linarith [hs.derivative]
  rw [← mul_assoc]
  exact (convex_closedBall z (D⁻¹/8)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ha x hx).1) (fun x hx => (ha x hx).2) (mem_closedBall_self (by positivity)) hw'
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Zone.Disc
section -- module Hilbert16.Flags.Zone.Motion
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
public structure MotionGap (P U : L.TargetFamily m B (Y := Y)) (δ : β → ℝ) : Prop where
  anchor : U.anchor = P.anchor
  place : (U.place - P.place) =O[m] δ
  target : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ
  center : ∀ j,L.dep j → (fun x => U.background x j (U.place x).re - P.background x j (P.place x).re) =O[m] δ
variable (h : P.MotionGap U δ) (S : P.Attains bg K)
include h S
namespace MotionGap
lemma free_difference (hi : ¬ L.dep i) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) : (U.path i - P.path i) =O[m] (P.speed i * δ) := by
  have he := (isBigO_refl (P.speed i) m).mul h.place.norm_left
  obtain ⟨M,hM⟩ := S.control (B+1)
  obtain ⟨R,_,hR⟩ := (P.front.bump 1).forward_estimate M 6 1 (le_refl i)
  refine IsBigO.trans ?_ he
  refine IsBigO.of_bound 4 ?_
  filter_upwards [hR 1 one_pos,(P.front.bump 1).forward_rates M,
    P.front_lower,hw,S.rates,hM,(he.trans_tendsto hd).eventually_le_const (by norm_num : (0:ℝ)<1/8)]
    with x hx hy hl hw hr hm he
  have hz : ‖U.place x-P.place x‖ * L.rate (P.anchor x) (S.test x) i (P.place x).re ≤ 1/8 := by
    rw [hr,mul_comm];exact he
  have hm' : L.Holo ((P.front.bump 1).B x) M (S.test x) :=
    hm.on_smaller (add_le_add_left (min_le_left ..) 1)
  have hu := L.disc_step (a:=P.anchor x) (B:=P.front.B x) (fun u h => (hy _ hm' u h i).1) (hx _ hm') hl (by rw [hr]; exact hw) hz
  rw [hr] at hu
  simp only [Pi.sub_apply,path,h.anchor]
  rw [L.free_path_independent _ _ (S.test x) _ hi,L.free_path_independent _ (P.background x) (S.test x) _ hi]
  exact hu.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
theorem path_difference (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) (hj : j ≤ i) :
    (U.path j - P.path j) =O[m] (P.speed j * δ) := by
  have H := S.forward_bounds hw
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hh : L.dep j
    · have ht (k) : (fun x => (L.coeff j k:ℂ)*(Complex.exp (U.path k x)-Complex.exp (P.path k x))) =O[m] (P.speed j * δ) := by
        by_cases hk : L.coeff j k = 0
        · simp only [hk,Complex.ofReal_zero,zero_mul];exact isBigO_zero _ _
        have hl := (L.coeff_le_child hk).trans_lt (L.child_lt hh)
        have he := hl.le.trans hj
        have hf := ih k hl he
        have hu := (H.smaller he).trans_tendsto hd
        have hv := exp_change (H.size k he) hf hu
        have hw : (P.weight k*(P.speed k*δ)) =O[m] (P.speed j * δ) := by
          rw [← mul_assoc]
          exact (H.chain j k hh hk).mul (isBigO_refl δ m)
        exact (hv.trans hw).const_mul_left _
      have he := (IsBigO.sum (s := Finset.univ) fun k _ => ht k).add ((h.target j hh).trans (H.constant j))
      refine he.congr_left fun x => ?_
      simp only [Pi.sub_apply,Finset.sum_apply,path]
      rw [L.path_rule (P.anchor x) (P.background x) j,L.path_rule (U.anchor x) (U.background x) j]
      simp only [rule,hh,ite_true,mul_sub,Finset.sum_sub_distrib]
      abel
    refine h.free_difference S hh ?_ ((H.smaller hj).trans_tendsto hd)
    filter_upwards [hw,H.sorted j hj] with x hw hs
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans hw
end MotionGap
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Motion
section -- module Hilbert16.Flags.Zone.Budget
noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Expansion Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M U p : ℝ} {i j : Fin (n+1)}
  (P : L.TargetFamily m B (Y:=Y))
public structure CoordinateBudget (e : Filter β) (i : Fin (n+1)) : Prop where
  large : ∀ j ≤ i, Tendsto (height j ∘ P.point) e atTop
  growth : ∀ j ≤ i, Subexponential e (height i ∘ P.point) (fun x => (P.point x).1 j)
variable {P}
lemma CoordinateBudget.bot : P.CoordinateBudget ⊥ i :=
  ⟨fun _ _ => tendsto_bot,fun _ _ _ _ => ⟨0,by simp⟩⟩
lemma CoordinateBudget.mono {s} (h : P.CoordinateBudget e i) (he : s ≤ e) : P.CoordinateBudget s i := by
  refine ⟨fun j hj => (h.large j hj).mono_left he,fun j hj c hc => ?_⟩
  obtain ⟨C,hC⟩ := h.growth j hj c hc
  exact ⟨C,hC.filter_mono he⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {k : ℕ}
lemma Tested.coordinateBudget [m.NeBot] (T : P.Tested bg J K k A U p) (hA : 0 < A)
    (he : e ≤ m) (ht : Tendsto P.select e (T.family.points k (T.family.zone i))) :
    P.CoordinateBudget e i := by
  let X := T.family
  have hsame := T.same_point.filter_mono he
  change ∀ᶠ x in e,T.family.point T.line (P.select x) = P.point x at hsame
  refine ⟨fun j hj => tendsto_atTop.mpr fun c => ?_, fun j hj c hc => ?_⟩
  · filter_upwards [ht.eventually ((X.re_large j k).mono_left (X.zone_le hj k) |>.eventually_ge_atTop c),hsame] with x hx he
    rw [comp_apply,← he]
    exact hx
  let b := 1+1/A
  have hb : 0 < b := by unfold b;positivity
  refine ⟨0,?_⟩
  filter_upwards [ht.eventually (X.re_buffer hA hj k),hsame,
    ht.eventually ((X.log_small j k (div_pos hc hb)).filter_mono (X.zone_le hj k))] with x hx he hh
  rw [comp_apply,← he]
  change ‖Complex.exp (X.logScale j (P.select x))‖ ≤ Real.exp (0-(-c)*X.re i (P.select x))
  rw [Complex.norm_exp,Real.exp_le_exp,neg_mul,zero_sub,neg_neg]
  calc
    _ ≤ c/b * X.re j (P.select x) := hh
    _ ≤ c/b * (b * X.re i (P.select x)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (div_pos hc hb).le
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hb.ne']
variable {P : L.TargetFamily m B (Y:=ι → ℂ)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} [l.NeBot] (h : P.TargetJets bg Q)
  (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
lemma TargetJets.budget_zone
    (hz : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    P.CoordinateBudget m i := by
  rcases m.eq_or_neBot with hm|hm
  · exact CoordinateBudget.bot.mono hm.le
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.coordinateBudget (by linarith [hM.large]) le_rfl (T.zone i hz)
lemma TargetJets.budget_part {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) (i : Fin (n+1)) :
    P.CoordinateBudget (P.part A p i δ) i := by
  rcases m.eq_or_neBot with hm|hm
  · exact CoordinateBudget.bot.mono (inf_le_left.trans hm.le)
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.coordinateBudget (by linarith [hM.large]) inf_le_left ((T.part i he).mono_right (T.family.active_zone i δ 0))
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Budget
section -- module Hilbert16.Flags.Segment.Master
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
public def MasterTrial (T : L.Moving m A B U p drift) (y : ι→ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) :=
  ∃ P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ), T.Origin i P ∧
    (∃ (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),P.TargetJets bg R ∧
      Gaussian.Request.Receding R y C (T.points 0 (T.zone i))) ∧
    (∃ (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),2 ≤ d ∧ X.TargetJets bg R ∧
      Gaussian.Request.Receding R y C (T.points 0 (T.zone i))) ∧
    (∃ k : ℕ,U ≤ (k:ℝ) ∧ P.Shift X k) ∧ X.point =ᶠ[T.points 0 (T.zone i)] g
variable [l.NeBot] {g : β × ℂ → Point n (ι→ℂ)}
    (hc : L.FreezeContext M y bg) (hp : 2 ≤ U)
include hc hp in
theorem MasterTrial.narrow [m.NeBot] (h : T.MasterTrial y bg i g) :
    Tendsto g (T.narrow i 0) (L.sampleBorder y bg i false) := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨_,_,_,_,hR,hr⟩,⟨_,_,hh⟩,hx⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  exact ((hR.arrives_border hr hp i false).mono_left
    (hP.joint.trans (hh.joints S i))).congr' (hx.filter_mono (T.narrow_zone i 0))
include hc hp in
theorem MasterTrial.reaches_fence (h : T.MasterTrial y bg i g) (hA : M ≤ A) :
    ∃ (X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)) (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),
      2 ≤ d ∧ X.TargetJets bg R ∧ Gaussian.Request.Receding R y C (T.points 0 (T.zone i)) ∧
      X.anchor =ᶠ[(T.points 0 (T.zone i))] T.a ∘ Prod.fst ∧ T.flank i 0 ≤ X.fence i (U+1) A ∧ X.point =ᶠ[T.flank i 0] g := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨d,R,C,hd,hR,hr⟩,⟨k,hk,hh⟩,hx⟩ := h
  have hv := T.flank_le i 0
  refine ⟨X,d,R,C,hd,hR,hr,?_,?_,hx.filter_mono hv⟩
  · rw [hh.anchor]
    exact hP.mono fun _ hx => hx.1
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  have hz := hP.zone
  have hu := (hh.zone S (by linarith [hc.fixed.large]) hp (lt_add_one U) hk hz).mono fun _ h => h.1
  have hl : ∀ᶠ x in (T.points 0 (T.zone i)),∀ j < i,0 ≤ height j (X.point x) := by
    have hb := hR.budget_zone hr hc.analytic hc.symm hc.fixed hA (hp.trans (lt_add_one U).le) hu
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact ((hb.large j hj.le).eventually_ge_atTop 0).mono fun _ hx _ => hx
    exact .of_forall fun _ h => (hj h).elim
  have hδ := hh.margin_close S (hz.mono (fun _ h => h.1.2.1))
  have hm := (hδ.mono_left hv).add hP.flank
  simp only [sub_add_cancel,add_zero] at hm
  exact le_inf (le_inf hv (le_principal_iff.mpr ((hu.and hl).filter_mono hv))) (map_le_iff_le_comap.mp hm)
include hc hp in
theorem uniform_flanks {s : Set (Point n (ι→ℂ))} (he : s ∈ L.sampleBorder y bg i true) (B : ℝ) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {g : β × ℂ → Point n (ι→ℂ)},
        (∀ᶠ x in m,T.a x ∈ S) → T.MasterTrial y bg i g → ∀ᶠ x in T.flank i 0,g x ∈ s := by
  filter_upwards [uniform_fences he B (hp.trans (lt_add_one U).le),eventually_ge_atTop M] with A hA hu
  obtain ⟨S,hS,hA⟩ := hA
  refine ⟨S,hS,fun {β} {m} {p} {drift} T {g} ha h => ?_⟩
  obtain ⟨X,_,_,_,hd,hR,hr,he',he,hx⟩ := h.reaches_fence hc hp hu
  have ha' : ∀ᶠ x in T.points 0 (T.zone i),X.anchor x ∈ S := by
    filter_upwards [(T.anchor _ _).eventually ha,he'] with x ha he
    rw [he]
    exact ha
  filter_upwards [(hA X ha' hR hr hd).filter_mono he,hx] with x hx he using he ▸ hx
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.Master
section -- module Hilbert16.Flags.Segment.Arrival
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer Expansion Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n q : ℕ} {M B A p U : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {g : β × ℂ → Point n (ι→ℂ)} {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1}
lemma crossing_sideTail {X Y : Type} (g : X → Point n Y) (D : Tree n Y (q+1)) (i) (d : ℝ) :
    Tree.crossingError g g (coord i ∘ g) D d = sideTail i D d ∘ g := by
  funext x
  simp only [Tree.crossingError,Collars.errorAt,sideTail,sidePiece,comp_apply,Pi.sub_apply,Pi.mul_apply,Finset.sum_apply]
  rfl
variable [l.NeBot] (hd : L.BorderTree y bg D h) (hc : L.FreezeContext M y bg) (hp : 2 ≤ U)
include hd hc hp
theorem BorderTree.narrow_crossing [m.NeBot] (ht : T.MasterTrial y bg (top h) g) (k : ℕ) :
    Tree.Crossing g g (coord (top h) ∘ g) (T.narrow (top h) k) D := by
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  rw [crossing_sideTail]
  have hw := (ht.narrow hc hp).mono_left (T.narrow_later _ (Nat.zero_le k))
  obtain ⟨C,hC⟩ := hd.1 false d
  exact ⟨C,hw.eventually hC⟩
theorem BorderTree.flank_crossing (d B : ℝ) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {g : β × ℂ → Point n (ι→ℂ)},
      (∀ᶠ x in m,T.a x ∈ S) → T.MasterTrial y bg (top h) g → ∀ k,Expansion.Estimate (T.flank (top h) k) (height (top h) ∘ g)
        (Tree.crossingError g g (coord (top h) ∘ g) D d) d := by
  obtain ⟨C,hC⟩ := hd.1 true d
  filter_upwards [Moving.uniform_flanks hc hp hC B] with A hA
  obtain ⟨S,hS,hA⟩ := hA
  refine ⟨S,hS,fun {β} {m} {p} {drift} T {g} ha ht k => ?_⟩
  rw [crossing_sideTail]
  exact ⟨C,(hA T ha ht).filter_mono (T.flank_later _ (Nat.zero_le k))⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Segment.Arrival
section -- module Hilbert16.Flags.Segment.Contact
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
variable {δ : ℝ}
omit [Fintype ι] in
lemma Origin.active (h : T.Origin i P) (he : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in T.points 0 (T.active i δ),P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B U i δ := by
  have hu := T.active_zone i δ 0
  filter_upwards [h.zone.filter_mono hu,h.filter_mono hu,T.here 0 (T.active i δ)] with x hz hx ht
  refine ⟨hz,fun j hj hv => ht.1.2 j hj (((T.D x.1).core_iff he).mpr ?_)⟩
  rw [hx.1,hx.2.1,hx.2.2] at hv
  exact hv
variable [l.NeBot] (h : T.MasterTrial y bg i g)
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
include h hc hA hp
theorem MasterTrial.reaches_active :
    ∃ (X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)) (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),
      X.TargetJets bg R ∧ Gaussian.Request.Receding R y C (T.points 0 (T.zone i)) ∧ X.point =ᶠ[(T.points 0 (T.zone i))] g ∧ X.place =ᶠ[(T.points 0 (T.zone i))] Prod.snd ∧
      ∀ δ ∈ Ioc (0:ℝ) 1,T.points 0 (T.active i δ) ≤ X.part A (U+1) i (2*δ) := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨d,R,C,hd,hR,hr⟩,⟨k,hk,hh⟩,hx⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  refine ⟨X,d,R,C,hR,hr,hx,?_,fun δ he => ?_⟩
  · rw [hh.place]
    exact hP.mono fun _ h => h.2.2
  have ht := T.active_zone i δ 0
  have hv : Tendsto id (T.points 0 (T.active i δ)) (T.points 0 (T.zone i)) := tendsto_id.mono_left ht
  exact le_inf ht (le_principal_iff.mpr ((hh.reindex hv).active (S.reindex hv)
    (by linarith [hc.fixed.large]) hp (lt_add_one U) hk he.1.le (by linarith [he.1]) (hP.active he)))
theorem MasterTrial.freezes {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
    (hf : L.RowFreezes bg y A i F S) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i δ),
      L.FrozenAt bg i F S N r (jetPrice i (g x) x.2 C) (g x) := by
  have he : Tendsto (fun x : ℝ => 2*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul 2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < 2*x
    exact mul_pos two_pos hx
  obtain ⟨X,_,_,_,hq,hr,hx,ht,hu⟩ := h.reaches_active hc hA hp
  filter_upwards [TestPath.small_parameters one_pos,he.eventually (hf X hq hr (hp.trans (lt_add_one U).le))] with δ hδ hf N
  obtain ⟨r,hr,C,hC⟩ := hf N
  refine ⟨r,hr,C,?_⟩
  have hs := T.active_zone i δ 0
  filter_upwards [hC.filter_mono (hu δ hδ),hx.filter_mono hs,ht.filter_mono hs] with x he hx ht
  rwa [hx,ht] at he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.Contact
section -- module Hilbert16.Flags.Segment.Site
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Response
variable [l.NeBot] (h : T.MasterTrial y bg i g)
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
include h hc hA hp
theorem MasterTrial.site {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) (1/2)) :
    ∃ H : Response.Site L i g Prod.snd (T.points 0 (T.active i δ)),Response.Active H bg (lift y) := by
  have hf : 2*δ ∈ Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  obtain ⟨X,_,_,_,hq,hr,hx,ht,hu⟩ := h.reaches_active hc hA hp
  obtain ⟨H,hH⟩ := active_site hc.analytic hc.symm hc.fixed hA hq hr (hp.trans (lt_add_one U).le) i hf
  have hv := hu δ ⟨he.1,by linarith [he.2]⟩
  have hs := T.active_zone i δ 0
  have hx := hx.filter_mono hs
  have ht := ht.filter_mono hs
  have hd : Response.cost i X.point X.place =ᶠ[T.points 0 (T.active i δ)] Response.cost i g Prod.snd := by
    filter_upwards [hx,ht] with x hx ht
    rw [Response.cost,Response.cost,hx,ht]
  have G : Response.Site L i g Prod.snd (T.points 0 (T.active i δ)) := by
    refine ⟨(H.large.mono_left hv).congr' hd,fun C => ?_⟩
    filter_upwards [(H.cover C).filter_mono hv,hx,ht] with x hy hx ht
    rwa [hx,ht] at hy
  refine ⟨G,?_,fun j hj => ?_,(hH.base.mono_left hv).congr' (hx.fun_comp Prod.snd),hc.analytic⟩
  · filter_upwards [hH.exacts.filter_mono hv,hx] with x he hx
    rwa [hx] at he
  obtain ⟨C,hC⟩ := hH.scales j hj
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono hv,hx,hd] with x he hx hd
  change ‖(X.point x).1 j‖ ≤ Real.exp (C*Response.cost i X.point X.place x) at he
  rwa [hd,hx] at he
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.Site
section -- module Hilbert16.Flags.Zone.Tiny
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TargetFamily
open Expansion
variable {α β Y Z : Type} {l : Filter α} {m s e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B C : ℝ} {i j : Fin (n+1)}
  (P : L.TargetFamily m B (Y:=Y)) (Q : L.TargetFamily s C (Y:=Z))
public structure TinyMove (e : Filter β) (i : Fin (n+1)) : Prop where
  anchor : Q.anchor = P.anchor
  place : Q.place = P.place
  gap : ∀ j,L.dep j → L.child j ≤ i → Decays e (height i ∘ P.point)
    (fun x => Q.background x j (Q.place x) - P.background x j (P.place x))
variable {P Q} (h : P.TinyMove Q e i) (S : P.CoordinateBudget e i)
include h S
namespace TinyMove
private lemma dependent (hj : L.dep j) (hc : L.child j ≤ i)
    (hd : ∀ k ≤ L.child j,Decays e (height i ∘ P.point) (fun x => (Q.point x).1 k-(P.point x).1 k)) :
    Decays e (height i ∘ P.point) (Q.path j - P.path j) := by
  have hv := (S.large i le_rfl).eventually_ge_atTop 0
  have he (k) : Decays e (height i ∘ P.point) (fun x => ((Q.point x).1 k-(P.point x).1 k) * (L.coeff j k:ℂ)) := by
    by_cases ht : L.coeff j k = 0
    · simp only [ht,Complex.ofReal_zero,mul_zero]
      exact ⟨1,one_pos,0,.of_forall fun _ => by simp only [norm_zero];positivity⟩
    have hb : Expansion.Bounded e (fun _ => (L.coeff j k:ℂ)) := ⟨_,.of_forall fun _ => le_rfl⟩
    exact (hd k (L.coeff_le_child ht)).mul_subexponential (hb.subexp hv)
  have ht := (Decays.sum (s:=Finset.univ) (fun k _ => he k) hv).add (h.gap j hj hc) hv
  refine Eq.mp (congrArg (Decays e (height i ∘ P.point)) ?_) ht
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,path,point]
  rw [L.path_rule (Q.anchor x) (Q.background x) j,L.path_rule (P.anchor x) (P.background x) j]
  simp only [rule,hj,ite_true,mul_comm _ (L.coeff j _:ℂ),mul_sub,Finset.sum_sub_distrib]
  abel
theorem lower (hj : j ≤ i) : Decays e (height i ∘ P.point) (fun x => (Q.point x).1 j - (P.point x).1 j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases ht : L.dep j
    · have hc := L.child_lt ht
      have hd := h.dependent S ht (hc.le.trans hj) (fun k hk => ih k (hk.trans_lt hc) ((hk.trans hc.le).trans hj))
      have hE := (hd.exp_sub_one (S.large i le_rfl)).mul_subexponential (S.growth j hj)
      refine Eq.mp (congrArg (Decays e (height i ∘ P.point)) ?_) hE
      funext x
      change (Complex.exp (Q.path j x - P.path j x)-1)*Complex.exp (P.path j x) = Complex.exp _ - Complex.exp _
      rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
      rfl
    refine ⟨1,one_pos,0,.of_forall fun x => ?_⟩
    change ‖Complex.exp (Q.path j x) - Complex.exp (P.path j x)‖ ≤ _
    rw [path,path,h.anchor,h.place,L.free_path_independent _ (Q.background x) (P.background x) _ ht,sub_self,norm_zero]
    positivity
theorem log_decay (hj : L.dep j) (hc : L.child j ≤ i) : Decays e (height i ∘ P.point) (Q.path j - P.path j) :=
  h.dependent S hj hc (fun _ hk => h.lower S (hk.trans hc))
end TinyMove
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Tiny
section -- module Hilbert16.Flags.Zone.Compared
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TargetFamily.TinyMove
open Expansion
variable {α β Y Z : Type} {l : Filter α} {m s e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B C : ℝ} {i j : Fin (n+1)}
  {P : L.TargetFamily m B (Y:=Y)} {Q : L.TargetFamily s C (Y:=Z)}
  (h : P.TinyMove Q e i) (S : P.CoordinateBudget e i)
private lemma angle_compare {a b : ℂ} (ha : 2 ≤ a.re) (he : ‖b-a‖ ≤ 1) :
    0 ≤ b.re/‖b‖ ∧ 0 ≤ a.re/‖a‖ ∧
    b.re/‖b‖ ≤ 4*(a.re/‖a‖) ∧ a.re/‖a‖ ≤ 4*(b.re/‖b‖) := by
  have hl := (Complex.abs_re_le_norm (b-a)).trans he
  have hn := (abs_norm_sub_norm_le b a).trans he
  rw [Complex.sub_re,abs_le] at hl
  rw [abs_le] at hn
  have hb : 1 ≤ b.re := by linarith [hl.1]
  have hs := Complex.re_le_norm a
  have ht := Complex.re_le_norm b
  have ha' : 0 < ‖a‖ := by linarith
  have hb' : 0 < ‖b‖ := by linarith
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ hb' ha']
    nlinarith only [mul_le_mul (show b.re ≤ 2*a.re by linarith [hl.2])
      (show ‖a‖ ≤ 2*‖b‖ by linarith [hn.1]) ha'.le (by linarith)]
  rw [← mul_div_assoc,div_le_div_iff₀ ha' hb']
  nlinarith only [mul_le_mul (show a.re ≤ 2*b.re by linarith [hl.1])
    (show ‖b‖ ≤ 2*‖a‖ by linarith [hn.2]) hb'.le (by linarith)]
include h S
theorem modulus (hj : L.dep j) (hc : L.child j ≤ i) :
    ∀ᶠ x in e,‖(Q.point x).1 j‖ ≤ 2*‖(P.point x).1 j‖ ∧ ‖(P.point x).1 j‖ ≤ 2*‖(Q.point x).1 j‖ := by
  have he := (h.log_decay S hj hc).tendsto (S.large i le_rfl)
  have hlog : ‖(0:ℂ)‖ < Real.log 2 := by rw [norm_zero];exact Real.log_pos (by norm_num)
  filter_upwards [he.norm.eventually_le_const hlog] with x hx
  have hu := (Complex.abs_re_le_norm (Q.path j x-P.path j x)).trans hx
  rw [Complex.sub_re,abs_le] at hu
  have hb (a b : ℂ) (he : a.re ≤ Real.log 2 + b.re) : ‖Complex.exp a‖ ≤ 2*‖Complex.exp b‖ := by
    simpa only [Complex.norm_exp,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr he
  exact ⟨hb (Q.path j x) (P.path j x) (by linarith [hu.2]),hb (P.path j x) (Q.path j x) (by linarith [hu.1])⟩
theorem weights (hj : L.dep j) (hc : L.child j ≤ i) (t : Option (Fin (n+1))) (ht : ∀ k ∈ t,k ≤ i) :
    ∀ᶠ x in e,compensated j t (Q.point x) ≤ 8*compensated j t (P.point x) ∧
      compensated j t (P.point x) ≤ 8*compensated j t (Q.point x) := by
  have ha := h.modulus S hj hc
  cases t with
  | none =>
    filter_upwards [ha] with x hx
    simp only [compensated,Option.elim_none,mul_one]
    constructor <;> linarith [hx.1,hx.2,norm_nonneg ((P.point x).1 j),norm_nonneg ((Q.point x).1 j)]
  | some k =>
    have hk := ht k (by simp)
    have he := (h.lower S hk).tendsto (S.large i le_rfl)
    filter_upwards [ha,he.norm.eventually_le_const (by norm_num : ‖(0:ℂ)‖ < 1),
      (S.large k hk).eventually_ge_atTop 2] with x hx he ht
    obtain ⟨hr,hs,hu,hv⟩ := angle_compare (a:=(P.point x).1 k) (b:=(Q.point x).1 k) ht he
    simp only [compensated,Option.elim_some]
    constructor
    · exact (mul_le_mul hx.1 hu hr (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hx.2 hv hs (by positivity)).trans_eq (by ring)
end Hilbert16.Flags.Layout.TargetFamily.TinyMove
end
end -- module Hilbert16.Flags.Zone.Compared
section -- module Hilbert16.Flags.Zone.Junction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Defects
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ} {d : Option ℝ}
  {i j : Fin (n+1)} {z : ℂ} {M K R X W : ℝ} (D : L.TestPath a b A B U p d)
public def junctionFactor (K : ℝ) := max (factor K+1) (64 * collarFactor K 8 (1/64) 1)
lemma TestPath.cover_junction (hi : i ≠ 0) (hz : z ∈ D.sector i) (hK : 4 ≤ K) (hr : -R ≤ z.re)
    (H : L.CostBounds a b M K R (1/64) 1 8 1 0 i z X W) :
    L.junctionWeight a b i z.re ≤ junctionFactor K * W := by
  have hW := (Real.exp_pos _).le.trans H.envelope
  let T := D.along i hi
  have hh := hz.2.1
  by_cases h : L.rate a b i z.re ≤ 8 * L.rate a b (prev i) z.re
  · have ht : L.speedAt a b i z.re ≤ 8 * L.rate a b (prev i) z.re :=
      (sub_le_self _ (D.rate_pos (prev i) hz.1).le).trans h
    have hu := T.collar_size D.exponent hz
    have hv := (T.strip (prev i) z (T.nest (prev_lt hi).le hz)).upper p D.exponent
    have hm : L.collarSize a b i z.re ≤ L.reScale a b (prev i) z := hu.trans hv
    have hb := H.collar z.re hr ht (L.collarSize a b i z.re) le_rfl (by rwa [one_mul])
    have hp : 0 ≤ L.targetWeight a b i z.re := div_nonneg (Real.exp_pos _).le (zero_le_one.trans (T.speed_fast hz.1))
    have he := (mul_le_mul_of_nonneg_right hm hp).trans hb
    rw [mul_comm (L.collarSize ..),T.collar_weight hz.1] at he
    exact (show _ ≤ (64 * collarFactor K 8 (1/64) 1)*W by linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
  have he := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg z.im)
  exact (H.tube (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)
variable (T : L.Moving m A B U p d) (ord : β × ℂ → Y)
theorem Moving.earlier_cutoff [m.NeBot] (hi : i ≠ 0) (k : ℕ) :
    ∃ C > 0, ∀ᶠ x in T.points k (T.sector i), ∀ j s, i ≤ j → L.dep j → L.child j < i → (∀ t ∈ s,t < i) →
      T.V i x ≤ C * compensated j s (T.point ord x) := by
  obtain ⟨K,hK,hk⟩ := T.request one_pos 4
  have hp : 0 < junctionFactor K := lt_of_lt_of_le (mul_pos (by norm_num) (collarFactor_pos ..)) (le_max_right _ _)
  have hc := T.compare hi ⟨one_pos,le_rfl⟩ hk (by norm_num : (0:ℝ)<1/64) one_pos (by norm_num : (0:ℝ) ≤ 8) one_pos (le_refl 0)
  refine ⟨junctionFactor K,hp,?_⟩
  filter_upwards [(T.anchor k _).eventually hc,T.here k (T.sector i)] with x hh hx j s hij hj hc hs
  let D := T.D x.1
  have ht := (T.stage_mono (Nat.zero_le k) _).trans hx.2
  have hz : x.2 ∈ D.sector i := hx.1
  have hu := (D.along i hi).collar_size D.exponent hz
  have ha : 0 ≤ L.collarSize (T.a x.1) (T.b x.1) i x.2.re :=
    div_nonneg (mul_nonneg (by positivity) (zero_le_one.trans ((D.along i hi).speed_fast hz.1))) (D.rate_pos _ hz.1).le
  have hd : D.Allowed (prev i) 1 x.2 (compensated j s (T.point ord x)) := by
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff _ j s le_rfl (D.sector_mono (prev_lt hi).le hz) hj ((prev_lt hi).trans_le hij)
      (le_prev hc) (fun t hv => le_prev (hs _ hv)) ⟨p,D.exponent,ha.trans hu⟩ (fun h => (lt_irrefl _ h).elim)
  obtain ⟨X,hX⟩ := hh _ ht _ hd
  exact D.cover_junction hi hz hK (by simpa only [neg_neg] using ht) hX
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Zone.Junction
section -- module Hilbert16.Flags.Zone.LowerCost
noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M U p : ℝ} {i : Fin (n+1)}
  (P : L.TargetFamily m B (Y:=Y))
public def EarlierCost (e : Filter β) (i : Fin (n+1)) :=
  ∃ C > 0, ∀ᶠ x in e, ∀ j s,i ≤ j → L.dep j → L.child j < i → (∀ t ∈ s,t < i) →
    ‖(P.point x).1 i‖ / P.speed i x ≤ C*compensated j s (P.point x)
variable {P}
lemma EarlierCost.bot : P.EarlierCost ⊥ i := ⟨1,one_pos,by simp⟩
lemma EarlierCost.mono {s} (h : P.EarlierCost e i) (he : s ≤ e) : P.EarlierCost s i :=
  let ⟨C,hC,h⟩ := h
  ⟨C,hC,h.filter_mono he⟩
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {k : ℕ}
lemma Tested.earlierCost [m.NeBot] (T : P.Tested bg J K k A U p)
    (he : e ≤ m) (ht : Tendsto P.select e (T.family.points k (T.family.sector i))) :
    P.EarlierCost e i := by
  by_cases hi : i = 0
  · subst i
    exact ⟨1,one_pos,.of_forall fun _ _ _ _ _ hh => (not_lt_of_ge (Fin.zero_le _) hh).elim⟩
  let X := T.family
  obtain ⟨F,hF,h⟩ := X.earlier_cutoff T.line hi k
  refine ⟨Real.exp 1*F,by positivity,?_⟩
  filter_upwards [ht.eventually h,ht.eventually (X.log_error i k),ht.eventually (X.here k _),
    T.same_point.filter_mono he,T.same.filter_mono he] with x h hh hz he ha j s hij hj hc hs
  have hu := h _ _ hij hj hc hs
  let D := X.D x
  let z := P.select x
  have hr := Matches.rates ha.2.1 D hz.1.1 i
  have hk : 0 < L.rate (X.a x) (X.b x) i (P.place x).re := D.rate_pos i hz.1.1
  have ht : L.rate (X.a x) (X.b x) i (P.place x).re = P.speed i x :=
    hr.trans (congrArg (fun a => L.rate a (P.background x) i (P.place x).re) ha.1)
  have hb : ‖X.Z i z‖ ≤ Real.exp 1 * Real.exp (X.val i z) := by
    change ‖Complex.exp (X.logScale i z)‖ ≤ _
    rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
    exact sub_le_iff_le_add.mp (abs_le.mp hh).2
  change X.point T.line z = P.point x at he
  rw [← he,← ht]
  change ‖X.Z i z‖ / _ ≤ _
  calc
    _ ≤ Real.exp 1 * X.V i z := (div_le_div_of_nonneg_right hb hk.le).trans_eq (mul_div_assoc ..)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq (mul_assoc ..).symm
variable {P : L.TargetFamily m B (Y:=ι → ℂ)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} [l.NeBot] (h : P.TargetJets bg Q)
  (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
lemma TargetJets.earlier_zone
    (hz : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    P.EarlierCost m i := by
  rcases m.eq_or_neBot with hm|hm
  · exact EarlierCost.bot.mono hm.le
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.earlierCost le_rfl ((T.zone i hz).mono_right (T.family.sectors 0 i))
lemma TargetJets.earlier_part {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) (i : Fin (n+1)) :
    P.EarlierCost (P.part A p i δ) i := by
  rcases m.eq_or_neBot with hm|hm
  · exact EarlierCost.bot.mono (inf_le_left.trans hm.le)
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  exact T.earlierCost inf_le_left ((T.part i he).mono_right ((T.family.active_zone i δ 0).trans (T.family.sectors 0 i)))
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.LowerCost
section -- module Hilbert16.Flags.EchoPrices
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B : ℝ} (i : Fin (n+1)) (a b : Point n Y)
public def WeightCover : Prop :=
  ∀ j s,L.dep j → L.child j ≤ i → (∀ k ∈ s,k ≤ i) → compensated j s b ≤ 8*compensated j s a
variable {L i a b} {u t : ℝ}
lemma WeightCover.jet (h : L.WeightCover i a b) {j : Fin (n+1)} (hj : j ≤ i)
    (ht : 0 ≤ t) (ha : L.JetDamped j a t u) : L.JetDamped j b (t/8) u := by
  cases ha with
  | zero => exact .zero
  | cutoff k s hd ho hl hs hx =>
    have hh := h k s hd (hl.trans hj) (fun v hv => (hs v hv).trans hj)
    refine .cutoff k s hd ho hl hs (hx.trans (Real.exp_le_exp.mpr ?_))
    nlinarith only [mul_le_mul_of_nonneg_left hh ht]
namespace TargetFamily
variable (P Q : L.TargetFamily m B (Y:=Y))
public def depthCost (i : Fin (n+1)) (x : β) := ‖(P.point x).1 i‖/P.speed i x
variable {P Q}
theorem TinyMove.covers (h : P.TinyMove Q e i) (S : P.CoordinateBudget e i) :
    ∀ᶠ x in e,L.WeightCover i (P.point x) (Q.point x) ∧ L.WeightCover i (Q.point x) (P.point x) := by
  have ht : ∀ᶠ x in e,∀ (j : Fin (n+1)) (s : Option (Fin (n+1))),L.dep j → L.child j ≤ i → (∀ k ∈ s,k ≤ i) →
      compensated j s (Q.point x) ≤ 8*compensated j s (P.point x) ∧ compensated j s (P.point x) ≤ 8*compensated j s (Q.point x) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    by_cases hj : L.dep j ∧ L.child j ≤ i ∧ (∀ k ∈ s,k ≤ i)
    · exact (h.weights S hj.1 hj.2.1 s hj.2.2).mono fun _ h _ _ _ => h
    exact .of_forall fun _ a b c => (hj ⟨a,b,c⟩).elim
  exact ht.mono fun _ h => ⟨fun j s hd hl hs => (h j s hd hl hs).1,fun j s hd hl hs => (h j s hd hl hs).2⟩
theorem EarlierCost.charge (h : P.EarlierCost e i) (hi : i ≠ 0) (ht : 0 < t) :
    ∃ s > (0:ℝ),∀ᶠ x in e,∀ v,L.JetDamped (prev i) (P.point x) t v → v ≤ Real.exp (-s*P.depthCost i x) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨t/C,div_pos ht hC,?_⟩
  filter_upwards [h] with x hx v hv
  cases hv with
  | zero => exact (Real.exp_pos _).le
  | cutoff j s hd ho hl hs hh =>
    have ho' : i ≤ j := by change i.val-1 < j.val at ho;change i.val ≤ j.val;omega
    have hV := hx _ _ ho' hd (hl.trans_lt (prev_lt hi)) (fun k hk => (hs k hk).trans_lt (prev_lt hi))
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left hV (div_pos ht hC).le
    rw [← mul_assoc,div_mul_cancel₀ _ hC.ne'] at he
    simpa only [depthCost,neg_mul] using neg_le_neg he
end TargetFamily
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.EchoPrices
section -- module Hilbert16.Flags.Sampling
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {s : Filter γ}
  {f : Frame α} {n d : ℕ} {L : Layout f l n} {B : ℝ}
  {P U : L.TargetFamily m B (Y:=ι→ℂ)} {y : ι→ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
public def Sampling (P : L.TargetFamily m B (Y:=ι→ℂ)) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (d : ℕ) : Prop :=
  ∃ Q : β → Gaussian.Request ι d,∃ C,Request.Receding Q y C m ∧ P.TargetJets bg Q
lemma Sampling.reindex (h : P.Sampling bg y d) {r : γ → β} (hr : Tendsto r s m) : (P.reindex hr).Sampling bg y d := by
  obtain ⟨Q,C,hq,ht⟩ := h
  refine ⟨Q ∘ r,C,⟨hq.value.comp hr,hq.jets.comp hr,hq.height.comp hr,hr.eventually hq.accurate⟩,
    ht.pos,hr.eventually ht.place,hr.eventually ht.target,?_⟩
  filter_upwards [hr.eventually ht.reach] with x hx
  exact ⟨hx.target,hx.center,hx.speed⟩
lemma Sampling.retarget [l.NeBot] (h : P.Sampling bg y d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (ht : ∀ᶠ x in m,∀ i,L.dep i → bg i (U.ord x) = U.background x i (U.place x))
    (hz : ∀ᶠ x in m,∀ i,L.dep i → U.background x i ∘ ofReal =ᶠ[𝓝 ((P.place x).re)] P.background x i ∘ ofReal)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(d+3))) : U.Sampling bg y d ∧ P.Shift U d := by
  obtain ⟨Q,C,hq,h⟩ := h
  let R := fun x => {Q x with target := U.ord x}
  have hr : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0)) := by
    filter_upwards [h.reach,ht,hz] with x hh ht hz
    refine ⟨ht,fun i hi => ?_,fun i hi => ?_⟩
    · rw [hp];exact (hh.center i hi).trans (hz i hi).eq_of_nhds.symm
    rw [hp];exact (hh.speed i hi).congr_of_eventuallyEq (hz i hi)
  refine ⟨?_,h.compare_shift hq hg ha hp hr d he⟩
  obtain ⟨D,hD⟩ := he.bound
  refine ⟨R,D+C,⟨hq.value,hq.jets,hq.height,?_⟩,h.pos,hp.symm ▸ h.place,.of_forall fun _ => rfl,hr⟩
  filter_upwards [hD,h.target,h.place,hq.accurate] with x hD ht hp ha
  change ‖U.ord x-(Q x).taylor‖ ≤ (D+C)*|(Q x).place.im|^(d+3)
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q x).target _).trans (add_le_add ?_ ha)
  simpa only [ht,hp,Pi.sub_apply,norm_pow,Real.norm_eq_abs,abs_abs] using hD
lemma Sampling.attains (h : P.Sampling bg y d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ j,L.dep j → bg j (star ∘ w) = star (bg j w)) :
    Nonempty (P.Attains bg univ) :=
  let ⟨_,_,hr,hq⟩ := h
  hq.attains hr hg hs univ_mem
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Sampling
section -- module Hilbert16.Flags.Segment.Tracks
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
theorem Origin.trial (h : T.Origin i P) (hd : 2 ≤ d) (hk : U ≤ (k:ℝ))
    (hp : P.Sampling bg y d) (hx : X.Sampling bg y d)
    (hs : P.Shift X k) (hg : X.point =ᶠ[(T.points 0 (T.zone i))] g) : T.MasterTrial y bg i g := by
  obtain ⟨_,_,ht,hq⟩ := hp
  obtain ⟨_,_,hr,hz⟩ := hx
  exact ⟨P,X,h,⟨_,_,_,hq,ht⟩,⟨_,_,_,hd,hz,hr⟩,⟨_,hk,hs⟩,hg⟩
public def Tracks (T : L.Moving m A B U p drift) (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) :=
  ∀ j ≤ i,Tendsto (coord j ∘ g - T.Z j) (T.points 0 (T.zone i)) (𝓝 0)
omit [Fintype ι] in
lemma Origin.coordinate (h : T.Origin i P) (j : Fin (n+1)) : coord j ∘ P.point =ᶠ[(T.points 0 (T.zone i))] T.Z j := by
  filter_upwards [h] with x hx
  change Complex.exp (L.path (P.anchor x) (P.background x) j (P.place x)) = _
  rw [hx.1,hx.2.1,hx.2.2]
  rfl
omit [Fintype ι] in
theorem Origin.tracks (h : T.Origin i P) (hg : X.point =ᶠ[(T.points 0 (T.zone i))] g)
    (he : X.TinyMove P (T.points 0 (T.zone i)) i ∧ X.CoordinateBudget (T.points 0 (T.zone i)) i) : T.Tracks i g := by
  intro j hj
  have hv := (he.1.lower he.2 hj).tendsto (he.2.large i le_rfl)
  have hn := hv.neg
  rw [neg_zero] at hn
  refine hn.congr' ?_
  filter_upwards [h.coordinate j,hg] with x hh hx
  rw [neg_sub,hx,Pi.sub_apply,←hh]
  rfl
theorem MasterTrial.tracks_zero (h : T.MasterTrial y bg 0 g) : T.Tracks 0 g := by
  obtain ⟨P,X,hP,_,_,⟨_,_,hh⟩,hx⟩ := h
  intro j hj
  have hu : ¬L.dep j := fun hu => (Fin.zero_le _).not_gt ((L.child_lt hu).trans_le hj)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hP.coordinate j,hx] with x he ht
  simp only [Pi.sub_apply,comp_apply,← ht,← he,coord,TargetFamily.point]
  rw [hh.anchor,hh.place,L.free_path_independent _ (X.background x) (P.background x) _ hu,sub_self]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.Tracks
section -- module Hilbert16.Flags.Segment.Restore
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
public structure Restores (T : L.Moving m A B U p drift) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) : Prop where
  expression : ∀ᶠ x in T.points 0 (T.zone i),∀ᶠ z in 𝓝 x.2,
    g (x.1,z) = L.jointPoint bg (T.a x.1) (z,(g (x.1,z)).2)
  smooth : ∀ k,T.Smooth 0 (T.zone i) (fun x => (g x).2 k)
  bound : ∀ k,∃ C : ℝ,∀ᶠ x in T.points 0 (T.zone i),‖fderiv ℝ (fun z => (g (x.1,z)).2 k) x.2‖ ≤ C
  defect : ∀ k,T.Costs i 0 (T.zone i) (delta (fun x => (g x).2 k))
  cover : ∀ᶠ x in T.points 0 (T.zone i),L.WeightCover i (g x) (T.point (Prod.snd ∘ g) x)
public def independentCurve (T : L.Moving m A B U p drift) (i : Fin (n+1))
    (g : β × ℂ → Point n (ι→ℂ)) (x : β × ℂ) (t : ℂ) : Point n (ι→ℂ) := by
  classical
  exact (fun j => if j ≤ i ∧ ¬L.dep j then T.Z j (x.1,t) else (lowerPoint i (g x)).1 j,(g (x.1,t)).2)
open Response
omit [Fintype ι] in
lemma Restores.independent (h : T.Restores bg i g) : ∀ᶠ x in (T.points 0 (T.zone i)),
    T.independentCurve i g x x.2 = lowerPoint i (g x) ∧
    ∀ᶠ z in 𝓝 x.2,L.Balanced bg (g (x.1,z)) ∧
      reset L i bg (T.independentCurve i g x z) = lowerPoint i (g (x.1,z)) := by
  classical
  filter_upwards [h.expression] with x he
  have hy : ∀ᶠ z in 𝓝 x.2,L.Balanced bg (g (x.1,z)) ∧
      ∀ j ≤ i,¬L.dep j → (T.independentCurve i g x z).1 j = (g (x.1,z)).1 j := by
    filter_upwards [he] with z hz
    refine ⟨?_,fun j hj hi => ?_⟩
    · rw [hz];exact L.joint_balanced _ _ _
    simp only [independentCurve,if_pos (And.intro hj hi)]
    rw [hz]
    exact congrArg Complex.exp (L.free_path_independent _ _ _ _ hi)
  refine ⟨Prod.ext (funext fun j => ?_) rfl,hy.mono fun z hz => ⟨hz.1,?_⟩⟩
  · by_cases hj : j ≤ i ∧ ¬L.dep j
    · exact (hy.self_of_nhds.2 j hj.1 hj.2).trans (if_pos hj.1).symm
    exact if_neg hj
  rw [reset,comp_apply,L.lower_rebuild hz.2 rfl,hz.1.fixed]
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.Restore
section -- module Hilbert16.Flags.Segment.TrackCosts
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
variable {δ : ℝ} {F G : β × ℂ → ℂ} {O : β → Set ℂ}
lemma Costs.of_le (h : T.Costs i k O F) (he : ∀ᶠ x in T.points k O,‖G x‖ ≤ ‖F x‖) :
    T.Costs i k O G := by
  obtain ⟨ε,he',r,hr,h⟩ := h
  refine ⟨ε,he',r,hr,?_⟩
  filter_upwards [he,h] with x he h
  rcases h with hz|⟨W,hw,hb⟩
  · rw [hz,norm_zero] at he
    exact .inl (norm_le_zero_iff.mp he)
  exact .inr ⟨W,hw,he.trans hb⟩
public def magnitude {E : Type} [Norm E] (f : β × ℂ → E) (x : β × ℂ) := (‖f x‖:ℂ)
@[simp] lemma norm_magnitude {E : Type} [NormedAddCommGroup E] (f : β × ℂ → E) (x : β × ℂ) :
    ‖magnitude f x‖ = ‖f x‖ := by simp [magnitude]
lemma Costs.magnitude (h : T.Costs i k O F) : T.Costs i k O (magnitude F) :=
  h.of_le (.of_forall fun _ => (norm_magnitude ..).le)
omit [Fintype ι] in
theorem Restores.jetCost (h : T.Restores bg i g) {r : ℝ} (hr : 0 < r)
    (he : ∀ᶠ x in T.points 0 (T.active i δ),L.JetDamped i (g x) r ‖G x‖) :
    T.Costs i 0 (T.active i δ) G := by
  refine ⟨1,⟨one_pos,le_rfl⟩,r/8,by positivity,?_⟩
  filter_upwards [he,h.cover.filter_mono (T.active_zone _ _ _),T.here 0 (T.active i δ)] with x he hc hx
  let D := T.D x.1
  have hu := hc.jet le_rfl hr.le he
  generalize hv : ‖G x‖ = v at hu
  cases hu with
  | zero => exact .inl (norm_eq_zero.mp hv)
  | cutoff j s hd ho hl hs hb =>
    refine .inr ⟨_,?_,hv.le.trans hb⟩
    simp only [Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff i j s le_rfl (D.zone_sector _ hx.1.1) hd ho hl hs ((D.motion i).buffer _ hx.1.1)
      (fun h => (lt_irrefl _ h).elim)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.TrackCosts
section -- module Hilbert16.Flags.Segment.TrackGrowth
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Response
variable {δ : ℝ} {F : β × ℂ → ℂ}
omit [Fintype ι] in
lemma Tracks.price (h : T.Tracks i g) :
    ∀ᶠ x in (T.points 0 (T.zone i)),T.re i x ≤ Response.cost i g Prod.snd x ∧
      Response.cost i g Prod.snd x ≤ T.re i x + 2 + costHeight i x.2 := by
  have he := (h i le_rfl).norm
  rw [norm_zero] at he
  filter_upwards [he.eventually_le_const one_pos] with x hx
  have hv : |((g x).1 i).re - T.re i x| ≤ 1 := (Complex.abs_re_le_norm _).trans hx
  unfold Response.cost
  constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2,costHeight_nonneg i x.2]
private lemma inverse_height (i : Fin (n+1)) (z : ℂ) (hz : |z.im| ≤ 1) (k : ℕ) :
    |z.im|^k * Real.exp ((k:ℝ)*costHeight i z) ≤ Real.exp k := by
  rw [Real.exp_nat_mul,← mul_pow,show (k:ℝ) = k * 1 by ring,Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  unfold costHeight
  split
  · rw [Real.exp_zero,mul_one];linarith [Real.add_one_le_exp 1]
  rw [Real.exp_log (by positivity)]
  by_cases he : |z.im| = 0
  · rw [he,zero_mul];exact (Real.exp_pos _).le
  rw [mul_add,mul_one,mul_inv_cancel₀ he]
  linarith [Real.add_one_le_exp 1]
omit [Fintype ι] in
theorem Tracks.poleGrowth (h : T.Tracks i g) (hb : ExpBound (T.points 0 (T.active i δ)) (Response.cost i g Prod.snd) F) :
    T.PoleGrowth i 0 (T.active i δ) F ∧ (i = Fin.last n → T.Growth i 0 (T.active i δ) F) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨k,hk⟩ := exists_nat_ge C
  have hv := T.active_zone i δ 0
  have hu : ∀ᶠ x in (T.points 0 (T.active i δ)),‖F x‖ ≤ Real.exp ((k:ℝ)*(T.re i x+2)+k*costHeight i x.2) := by
    filter_upwards [hC,h.price.filter_mono hv,((T.re_large i 0).eventually_ge_atTop 0).filter_mono hv] with x hx hy hz
    refine hx.trans (Real.exp_le_exp.mpr ?_)
    rw [← mul_add]
    exact mul_le_mul hk hy.2 (hz.trans hy.1) (Nat.cast_nonneg _)
  refine ⟨⟨k,k,by positivity,3*(k:ℝ),by positivity,?_⟩,fun hi => ⟨k,by positivity,2*(k:ℝ),by positivity,?_⟩⟩
  · filter_upwards [hu,(T.height_small i 0).filter_mono hv] with x hx hy
    rw [Real.exp_add,mul_comm] at hx
    calc
      _ ≤ |x.2.im|^k * (Real.exp ((k:ℝ)*costHeight i x.2)*Real.exp ((k:ℝ)*(T.re i x+2))) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ Real.exp k * Real.exp ((k:ℝ)*(T.re i x+2)) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (inverse_height i _ hy _) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add];congr 1;ring
  filter_upwards [hu] with x hx
  rw [costHeight,if_pos hi,mul_zero,add_zero,mul_add,mul_comm (k:ℝ) 2] at hx
  exact hx
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.TrackGrowth
section -- module Hilbert16.Flags.Segment.CurveFirst
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Response
variable {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)} {δ : ℝ}
theorem Restores.first (h : T.Restores bg i g) (ht : T.Tracks i g)
    {H : Response.Site L i g Prod.snd (T.points 0 (T.active i δ))} (ha : Response.Active H bg (lift y))
    (hs : samples L i g Prod.snd bg F S (T.points 0 (T.active i δ))) :
    T.PoleGrowth i 0 (T.active i δ) (F ∘ g) ∧
    (i = Fin.last n → T.Growth i 0 (T.active i δ) (F ∘ g)) ∧
    T.PoleGrowth i 0 (T.active i δ) (magnitude (fun x => fderiv ℝ (S.frozen (g x)) (lowerPoint i (g x)))) ∧ T.Costs i 0 (T.active i δ) (magnitude (fun x => fderiv ℝ (S.live-S.frozen (g x)) (lowerPoint i (g x)))) := by
  have he := H.equivalent.mp hs
  have hp := he.1.pair 1
  have hu : ExpBound (T.points 0 (T.active i δ)) (Response.cost i g Prod.snd) (F ∘ g) := by
    apply (hp.exp.size 0 (Nat.zero_le _)).of_le
    filter_upwards [he.2,ha.exacts] with x hx ha
    rw [comp_apply,hx.self_of_nhds _ ha rfl,norm_iteratedFDeriv_zero]
    exact le_rfl
  have hv := ht.poleGrowth hu
  refine ⟨hv.1,hv.2,?_,?_⟩
  · obtain ⟨_,_,hp⟩ := hp
    have hu := (H.masks.exp_iff.mpr hp.frozen).size 1 le_rfl
    have hd : ExpBound (T.points 0 (T.active i δ)) (Response.cost i g Prod.snd) (magnitude (fun x => fderiv ℝ (S.frozen (g x)) (lowerPoint i (g x)))) := by
      refine hu.of_le (.of_forall fun x => ?_)
      rw [norm_magnitude,norm_iteratedFDeriv_one]
      exact le_rfl
    exact (ht.poleGrowth hd).1
  obtain ⟨r,hr,C,hC⟩ := hs 1
  apply h.jetCost hr
  filter_upwards [hC,H.cover 1] with x hx hc
  apply hc.reduce hx.error le_rfl (norm_nonneg _)
  rw [norm_magnitude,←norm_iteratedFDeriv_one]
  exact jetSize.single _ _ le_rfl
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.CurveFirst
section -- module Hilbert16.Flags.Segment.CurveSample
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Response
variable {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)} {δ : ℝ}
public def resetFormula (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (S : RowFormula n (ι→ℂ)) : RowFormula n (ι→ℂ) :=
  ⟨S.live ∘ reset L i bg,fun z => S.frozen z ∘ reset L i bg⟩
theorem reset_samples {H : Response.Site L i g Prod.snd (T.points 0 (T.active i δ))} (ha : Response.Active H bg (lift y))
    (hs : samples L i g Prod.snd bg F S (T.points 0 (T.active i δ))) :
    samples L i g Prod.snd bg F (resetFormula L bg i S) (T.points 0 (T.active i δ)) := by
  obtain ⟨hf,he⟩ := H.equivalent.mp hs
  have hb : ((lowerPoint i ∘ g)) =ᶠ[(T.points 0 (T.active i δ))] Reexpansion.read (fun _ => reset L i bg) ((lowerPoint i ∘ g)) :=
    ha.exacts.mono fun _ h => (reset_here h).symm
  apply H.restore ((hf.shift hb).comp (f:=fun _ => reset L i bg) (x:=(lowerPoint i ∘ g)) ha.reset)
  filter_upwards [he] with x hx
  filter_upwards [hx] with w hw v hv he
  change F v = S.live (reset L i bg w)
  rw [←he,reset_here hv]
  exact he.symm ▸ hw _ hv he
theorem Restores.read_curve (ht : T.Restores bg i g) {H : Response.Site L i g Prod.snd (T.points 0 (T.active i δ))}
    (ha : Response.Active H bg (lift y)) (hs : samples L i g Prod.snd bg F S (T.points 0 (T.active i δ)))
    (hv : ∀ᶠ x in (T.points 0 (T.active i δ)),ContinuousAt ((T.independentCurve i g) x) x.2) :
    ∀ᶠ x in (T.points 0 (T.active i δ)),sectionAt x.1 (F ∘ g) =ᶠ[𝓝 x.2] (resetFormula L bg i S).live ∘ (T.independentCurve i g) x := by
  have he := (H.equivalent.mp hs).2
  filter_upwards [ht.independent.filter_mono (T.active_zone i δ 0),he,(ha.reset.pair 1).exp.regular,hv]
    with x hx he hr hv
  have h₁ : (reset L i bg) ((T.independentCurve i g) x x.2) = lowerPoint i (g x) := hx.2.self_of_nhds.2
  have h₂ : Tendsto (reset L i bg ∘ (T.independentCurve i g) x) (𝓝 x.2) (𝓝 (lowerPoint i (g x))) := by
    rw [←h₁]
    have hr : ContinuousAt (reset L i bg) ((T.independentCurve i g) x x.2) := by rw [hx.1];exact hr.continuousAt
    exact hr.comp hv
  filter_upwards [hx.2,h₂.eventually he] with z hz he using he _ hz.1 hz.2.symm
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.CurveSample
section -- module Hilbert16.Flags.Segment.FreeCurve
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
variable [l.NeBot] {j : Fin (n+1)}
  (h : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg) (hj : j ≤ i) (hf : ¬L.dep j)
include h hc hj hf
lemma MasterTrial.free_log : ∀ᶠ x in (T.points 0 (T.zone i)),AnalyticAt ℂ (L.path (T.a x.1) (T.b x.1) j) x.2 := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,_⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  obtain ⟨C,hm⟩ := S.control B
  have hz := hP.zone
  have hu := (S.forward_bounds (hz.mono (fun _ h => h.1.2.1))).grows i
  filter_upwards [hP,hz,hm,S.rates,P.front_strip C 2 i,
    hu.eventually_gt_atTop 0] with x he hz hm hr ha hu
  have hs : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (S.test x) i (P.place x).re := by
    rw [hr,le_div_iff₀ hu];exact hz.1.2.1
  have hh := (ha _ hm hz.1.1 _ hs).2.2 _ hj
  have hv : L.path (P.anchor x) (S.test x) j = L.path (T.a x.1) (T.b x.1) j := by
    rw [he.1]
    exact funext fun _ => L.free_path_independent _ _ _ _ hf
  rwa [point_re_im,hv,he.2.2] at hh
lemma MasterTrial.free_speed [m.NeBot] (hA : 0 < A) :
    ExpBound (T.points 0 (T.zone i)) (T.re i) (fun x => fderiv ℝ (sectionAt x.1 (T.Z j)) x.2) := by
  let b := 1+1/A
  have hb : 0 < b := by unfold b;positivity
  have ht := T.zone_le hj 0
  refine ⟨2*b,?_⟩
  filter_upwards [h.free_log hc hj hf,T.re_buffer hA hj 0,(T.log_small j 0 one_pos).filter_mono ht,
    (T.re_exp j 0).filter_mono ht,T.here 0 (T.zone i),
    (T.val_large j 0 _).eventually (Defects.poly_exp 2 2 (by norm_num : (0:ℝ)<1/2))]
    with x ha hr hl he hx hy
  let D := T.D x.1
  have hs := D.sector_mono hj (D.zone_sector i hx.1)
  let f := L.path (T.a x.1) (T.b x.1) j
  have hz : ‖T.Z j x‖ ≤ Real.exp (b*T.re i x) := by
    rw [Z,TestPath.Z,Complex.norm_exp,Real.exp_le_exp]
    rw [one_mul] at hl
    exact hl.trans ((le_abs_self _).trans hr)
  have hp := D.rates j _ hs.1
  have hu : 2*L.rate (T.a x.1) (T.b x.1) j x.2.re ≤ Real.exp (b*T.re i x) := by
    change 2*(T.val j x)^2 ≤ Real.exp (1/2*T.val j x) at hy
    rw [one_div_mul_eq_div] at hy
    calc
      _ ≤ 2*(T.val j x)^2 := by
        apply mul_le_mul_of_nonneg_left (hp.upper.trans ?_) two_pos.le
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1:ℝ)≤16).trans hp.large) (by norm_num)
      _ ≤ b*T.re i x := hy.trans (he.trans ((le_abs_self _).trans hr))
      _ ≤ _ := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.exp_pos _).le
  intro v hv
  have hd := (D.motion j).derivative _ (D.strip_mem hs) v hv
  have hw := ((ha.restrictScalars (𝕜:=ℝ)).differentiableAt.hasFDerivAt.cexp).fderiv
  change ‖fderiv ℝ (fun z => Complex.exp (f z)) x.2 v‖ ≤ _
  rw [hw,smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_mul hz (hd.trans hu) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by rw [←Real.exp_add];congr 1;ring)
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.FreeCurve
section -- module Hilbert16.Flags.Segment.ReadCurve
noncomputable section
open Function Complex Set Filter Topology
namespace Hilbert16.CauchyGreen
variable {E Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
public def wirtinger (f : ℂ → E) (z : ℂ) := (2:ℂ)⁻¹ • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)
lemma wirtinger_scalar (f : ℂ → ℂ) (z : ℂ) : wirtinger f z = dbar f z := by
  simp only [wirtinger,dbar,smul_eq_mul,div_eq_mul_inv,mul_comm]
variable {f : ℂ → E} {G : E → Z} {z : ℂ}
lemma wirtinger_chain (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ G (f z)) :
    wirtinger (G ∘ f) z = fderiv ℝ G (f z) (wirtinger f z) := by
  have hd := hg.hasFDerivAt.restrictScalars ℝ
  unfold wirtinger
  rw [(hd.comp z hf.hasFDerivAt).fderiv,hd.fderiv]
  change _ = fderiv ℂ G (f z) _
  rw [map_smul,map_add,map_smul]
  rfl
omit [IsScalarTower ℝ ℂ E] in
lemma wirtinger_le (f : ℂ → E) (z : ℂ) : ‖wirtinger f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h := norm_add_le (fderiv ℝ f z 1) (I • fderiv ℝ f z I)
  have h₁ := (fderiv ℝ f z).le_opNorm 1
  have h₂ := (fderiv ℝ f z).le_opNorm I
  simp only [norm_smul,norm_I,norm_one,mul_one,one_mul] at h h₁ h₂
  rw [wirtinger,norm_smul,norm_inv,show ‖(2:ℂ)‖=2 by norm_num]
  linarith
lemma dbar_read_le {G H : E → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ G (f z)) (hh : DifferentiableAt ℂ H (f z)) :
    ‖dbar (G ∘ f) z‖ ≤ ‖fderiv ℝ H (f z)‖ * ‖wirtinger f z‖ +
      ‖fderiv ℝ (G-H) (f z)‖ * ‖fderiv ℝ f z‖ := by
  have ht := hh.restrictScalars ℝ
  have he := hg.sub ht
  have hn : G ∘ f = H ∘ f + (G-H) ∘ f := by funext; simp
  have ha : dbar (H ∘ f + (G-H) ∘ f) z = dbar (H ∘ f) z + dbar ((G-H) ∘ f) z :=
    Gluing.dbar_add (ht.comp z hf) (he.comp z hf)
  rw [hn,ha,← wirtinger_scalar,← wirtinger_scalar,wirtinger_chain hf hh]
  refine (norm_add_le _ _).trans (add_le_add ((fderiv ℝ H _).le_opNorm _) ((wirtinger_le _ _).trans ?_))
  rw [fderiv_comp z he hf]
  exact ContinuousLinearMap.opNorm_comp_le _ _
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.Flags.Segment.ReadCurve
section -- module Hilbert16.Flags.Segment.VectorCurve
noncomputable section
open Function Complex Set Filter Topology
namespace Hilbert16.CauchyGreen
variable {E I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {g : ℂ → E} {z : ℂ}
open ContinuousLinearMap
lemma speed_projection (hf : DifferentiableAt ℝ g z) (P : E →L[ℂ] ℂ) (u : ℂ) :
    P (fderiv ℝ g z u) = fderiv ℝ (P ∘ g) z u :=
  (congrArg (fun D : ℂ →L[ℝ] ℂ => D u)
    (((P.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt).fderiv)).symm
lemma defect_projection (hf : DifferentiableAt ℝ g z) (P : E →L[ℂ] ℂ) :
    P (wirtinger g z) = dbar (P ∘ g) z := by
  rw [←wirtinger_scalar,wirtinger_chain hf P.differentiableAt,(P.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl
variable {f : ℂ → (I → ℂ) × (J → ℂ)} {C : ℝ}
lemma speed_vector (hf : DifferentiableAt ℝ f z) (hC : 0 ≤ C)
    (ha : ∀ i,‖fderiv ℝ (fun w => (f w).1 i) z‖ ≤ C)
    (hb : ∀ j,‖fderiv ℝ (fun w => (f w).2 j) z‖ ≤ C) : ‖fderiv ℝ f z‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun u hu => ?_
  have ht (P : ((I → ℂ) × (J → ℂ)) →L[ℂ] ℂ) (h : ‖fderiv ℝ (P ∘ f) z‖ ≤ C) :
      ‖P (fderiv ℝ f z u)‖ ≤ C := by
    rw [speed_projection hf]
    exact ((fderiv ℝ (P ∘ f) z).le_opNorm u).trans (by rwa [hu,mul_one])
  exact max_le ((pi_norm_le_iff_of_nonneg hC).mpr fun i => ht ((proj i).comp (ContinuousLinearMap.fst ℂ (I → ℂ) (J → ℂ))) (ha i))
    ((pi_norm_le_iff_of_nonneg hC).mpr fun j => ht ((proj j).comp (ContinuousLinearMap.snd ℂ (I → ℂ) (J → ℂ))) (hb j))
lemma defect_vector (hf : DifferentiableAt ℝ f z)
    (ha : ∀ i,DifferentiableAt ℂ (fun w => (f w).1 i) z) :
    ‖wirtinger f z‖ ≤ ∑ j,‖dbar (fun w => (f w).2 j) z‖ := by
  let C := ∑ j,‖dbar (fun w => (f w).2 j) z‖
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine max_le ((pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg hc).mpr fun j => ?_)
  · have he := defect_projection hf ((proj i).comp (ContinuousLinearMap.fst ℂ (I → ℂ) (J → ℂ)))
    change (wirtinger f z).1 i = dbar (fun w => (f w).1 i) z at he
    rw [he,dbar_eq_zero (ha i),norm_zero]
    exact hc
  have he := defect_projection hf ((proj j).comp (ContinuousLinearMap.snd ℂ (I → ℂ) (J → ℂ)))
  change (wirtinger f z).2 j = dbar (fun w => (f w).2 j) z at he
  rw [he]
  exact Finset.single_le_sum (f := fun j => ‖dbar (fun w => (f w).2 j) z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.Flags.Segment.VectorCurve
section -- module Hilbert16.Flags.Segment.UniformCurve
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Response CauchyGreen
variable [l.NeBot] (h : T.MasterTrial y bg i g)
    (hc : L.FreezeContext M y bg) (ht : T.Restores bg i g)
include h hc
lemma MasterTrial.independent_hol : ∀ᶠ x in (T.points 0 (T.zone i)),∀ j,AnalyticAt ℂ (fun z => ((T.independentCurve i g) x z).1 j) x.2 := by
  classical
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i ∧ ¬L.dep j
  · filter_upwards [h.free_log hc hj.1 hj.2] with x hx
    simp only [independentCurve,if_pos hj]
    exact hx.cexp
  exact .of_forall fun x => by simp only [independentCurve,if_neg hj];exact analyticAt_const
include ht
lemma Restores.independent_smooth : ∀ᶠ x in (T.points 0 (T.zone i)),ContDiffAt ℝ 1 ((T.independentCurve i g) x) x.2 := by
  filter_upwards [h.independent_hol hc,eventually_all.mpr ht.smooth] with x ha hb
  exact (contDiffAt_pi.mpr fun j => (ha j).restrictScalars.contDiffAt).prodMk (contDiffAt_pi.mpr hb)
variable [m.NeBot]
lemma Restores.independent_speed (hA : 0 < A) :
    ExpBound (T.points 0 (T.zone i)) (T.re i) (fun x => fderiv ℝ ((T.independentCurve i g) x) x.2) := by
  classical
  have hu := T.re_large i 0
  have ha (j) : ExpBound (T.points 0 (T.zone i)) (T.re i) (fun x => fderiv ℝ (fun z => ((T.independentCurve i g) x z).1 j) x.2) := by
    by_cases hj : j ≤ i ∧ ¬L.dep j
    · simp only [independentCurve,if_pos hj];exact h.free_speed hc hj.1 hj.2 hA
    simp only [independentCurve,if_neg hj,fderiv_const_apply]
    exact ExpBound.const hu 0
  have hb (j) : ExpBound (T.points 0 (T.zone i)) (T.re i) (fun x => fderiv ℝ (fun z => ((T.independentCurve i g) x z).2 j) x.2) := by
    obtain ⟨C,hC⟩ := ht.bound j
    exact ExpBound.bounded hu hC
  obtain ⟨D,_,hd⟩ := ExpBound.common hu ha
  obtain ⟨E,_,he⟩ := ExpBound.common hu hb
  refine ⟨max D E,?_⟩
  filter_upwards [hd,he,ht.independent_smooth h hc,hu.eventually_ge_atTop 0] with x hd he hv hu
  refine speed_vector (hv.differentiableAt one_ne_zero) (Real.exp_pos _).le ?_ ?_
  · exact fun j => (hd j).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
  exact fun j => (he j).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hu))
lemma Restores.independent_defect :
    T.Costs i 0 (T.zone i) (magnitude (fun x => wirtinger ((T.independentCurve i g) x) x.2)) := by
  let A := fun j => delta (fun x => (g x).2 j)
  have he := Costs.sum (Finset.univ : Finset ι) (fun j _ => (ht.defect j).magnitude)
  refine he.of_le ?_
  filter_upwards [ht.independent_smooth h hc,h.independent_hol hc] with x hv ha
  rw [norm_magnitude,Finset.sum_apply]
  have hh := defect_vector (hv.differentiableAt one_ne_zero) (fun j => (ha j).differentiableAt)
  change ‖wirtinger ((T.independentCurve i g) x) x.2‖ ≤ ∑ j,‖A j x‖ at hh
  exact hh.trans (by
    change _ ≤ ‖∑ j,(‖A j x‖:ℂ)‖
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)])
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.UniformCurve
section -- module Hilbert16.Flags.Segment.LiveCurve
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
open Response CauchyGreen
variable {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)} {δ : ℝ}
variable [l.NeBot] [m.NeBot] (h : T.Restores bg i g) (ht : T.Tracks i g)
    (hm : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
include h ht hm hc hA hp
theorem Restores.activeRow (he : δ ∈ Ioc (0:ℝ) (1/2))
    (hs : samples L i g Prod.snd bg F S (T.points 0 (T.active i δ))) : T.ActiveRow i δ (F ∘ g) := by
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have huv := T.active_zone i δ 0
  obtain ⟨H,hH⟩ := hm.site hc hA hp he
  let R := resetFormula L bg i S
  let D := magnitude (fun x => fderiv ℝ (R.frozen (g x)) (((lowerPoint i ∘ g)) x))
  let E := magnitude (fun x => fderiv ℝ (R.live - R.frozen (g x)) (((lowerPoint i ∘ g)) x))
  let P := magnitude (fun x => wirtinger ((T.independentCurve i g) x) x.2)
  let Q := magnitude (fun x => fderiv ℝ ((T.independentCurve i g) x) x.2)
  have hr := reset_samples hH hs
  obtain ⟨hb,ho,hd,hf⟩ := h.first ht hH hr
  have hP : T.Costs i 0 (T.active i δ) P := (h.independent_defect hm hc).restrict huv
  have hQ : T.PoleGrowth i 0 (T.active i δ) Q := by
    obtain ⟨C,hC⟩ := h.independent_speed hm hc (by linarith [hc.fixed.large])
    apply Growth.pole
    refine ⟨max 0 C,le_max_left _ _,0,le_rfl,?_⟩
    filter_upwards [hC.filter_mono huv,((T.re_large i 0).eventually_ge_atTop 0).filter_mono huv] with x hh hx
    unfold Q
    rw [norm_magnitude,add_zero]
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hx))
  have hK : T.Costs i 0 (T.active i δ) (D*P+Q*E) := (hP.active_mul hδ hd).add (hf.active_mul hδ hQ)
  have hv := (h.independent_smooth hm hc).filter_mono huv
  have hz := h.read_curve hH hs (hv.mono fun _ hh => hh.continuousAt)
  obtain ⟨_,_,_,hq⟩ := hr 1
  have hh : ∀ᶠ x in (T.points 0 (T.active i δ)),ContDiffAt ℝ 1 (sectionAt x.1 (F ∘ g)) x.2 ∧
      ‖delta (F ∘ g) x‖ ≤ ‖(D*P+Q*E) x‖ := by
    filter_upwards [hv,hz,hq,h.independent.filter_mono huv] with x hv hz hq hx
    have ha : ContDiffAt ℝ 1 R.live ((T.independentCurve i g) x x.2) := by rw [hx.1];exact hq.smooth
    have ht : DifferentiableAt ℂ (R.frozen (g x)) ((T.independentCurve i g) x x.2) := by rw [hx.1];exact hq.hol.differentiableAt
    refine ⟨(ha.comp _ hv).congr_of_eventuallyEq hz,?_⟩
    rw [delta,Gluing.dbar_congr hz]
    have hd := dbar_read_le (hv.differentiableAt one_ne_zero) (ha.differentiableAt one_ne_zero) ht
    rw [hx.1] at hd
    refine hd.trans_eq ?_
    simp only [Pi.add_apply,Pi.mul_apply,D,E,P,Q,magnitude,comp_apply,← Complex.ofReal_mul,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    ring
  exact ⟨⟨hh.mono fun _ h => h.1,hb,hK.of_le (hh.mono fun _ h => h.2)⟩,ho⟩
theorem Restores.nearRow (hf : L.RowFreezes bg y A i F S) : T.NearRow i (F ∘ g) := by
  filter_upwards [hm.freezes hc hA hp hf,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/2)]
    with δ hs he using h.activeRow ht hm hc hA hp he hs
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.LiveCurve
section -- module Hilbert16.Flags.Segment.TrackPhase
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
omit [Fintype ι] in
theorem Tracks.sidePhase {g : Fin (n+1) → β × ℂ → Point n (ι→ℂ)}
    (hg : ∀ i,T.Tracks i (g i)) : T.SidePhase (fun i => coord i ∘ g i) := by
  intro i
  have hv := ((hg i i le_rfl).mono_left (T.flank_le i 0)).norm
  rw [norm_zero] at hv
  refine ⟨1,?_⟩
  filter_upwards [hv.eventually_le_const one_pos] with x hx
  simpa only [Pi.sub_apply,norm_sub_rev] using hx
end Hilbert16.Flags.Layout.Moving
end
end -- module Hilbert16.Flags.Segment.TrackPhase
section -- module Hilbert16.Flags.Segment.AtMotion
noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
variable {g : β × ℂ → Point n (ι→ℂ)}
variable {q : ℕ} {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1}
    (hd : L.TargetTree M y bg J D h)
include hd
theorem TargetTree.next (t : ℝ) :
    L.TargetTree M y bg J (D.next t) ((Nat.le_succ _).trans h) :=
  ⟨hd.legal.unroll.2 t,hd.border.2 t,hd.frozen.2 t⟩
theorem TargetTree.at_motion [l.NeBot] [m.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A)
    (hp : 2 ≤ U) (hs : T.Restores bg (top h) g) (ht : T.Tracks (top h) g)
    (hm : T.MasterTrial y bg (top h) g) :
    T.NearRow (top h) (D.root ∘ g) ∧ Tree.Crossing g g (coord (top h) ∘ g) (T.narrow (top h) 0) D := by
  obtain ⟨S,hS⟩ := hd.frozen.1
  exact ⟨hs.nearRow ht hm hc hA hp (hS A hA),hd.border.narrow_crossing hc hp hm 0⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Segment.AtMotion
section -- module Hilbert16.Flags.Sight
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
public structure Sight (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι → ℝ) (i : Fin (n+1)) where
  β : Type
  point : β → Point n (ι→ℂ)
  place : β → ℂ
  region : ℝ → Filter β
  site : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ H : Site L i point place (region δ),Active H bg (lift y)
namespace Sight
variable (P : L.Sight bg y i) {F G : Point n (ι→ℂ) → ℂ}
public def Tests (F : (Point n (ι → ℂ) → ℂ)) := ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ S,samples L i P.point P.place bg F S (P.region δ)
theorem Tests.constant (z : ℂ) : P.Tests (fun _ => z) := by
  filter_upwards [P.site] with δ h
  obtain ⟨H,_⟩ := h
  exact ⟨⟨fun _ => z,fun _ _ => z⟩,H.restore (.constant z) (.of_forall fun _ => .of_forall fun _ _ _ _ => rfl)⟩
variable {P}
theorem Tests.sense (h : P.Tests F) (v : (Point n (ι → ℂ))) : P.Tests (sense L bg v F) := by
  filter_upwards [P.site,h] with δ h hh
  obtain ⟨H,hH⟩ := h
  obtain ⟨S,hs⟩ := hh
  exact ⟨_,hH.sense v hs⟩
theorem Tests.add (h : P.Tests F) (k : P.Tests G) : P.Tests (F + G) := by
  filter_upwards [P.site,h,k] with δ h hf hg
  obtain ⟨H,_⟩ := h
  obtain ⟨S,hS⟩ := hf
  obtain ⟨T,hT⟩ := hg
  obtain ⟨p,hp⟩ := H.equivalent.mp hS
  obtain ⟨q,hq⟩ := H.equivalent.mp hT
  let K : RowFormula n ((ι → ℂ)) := ⟨S.live + T.live,S.frozen + T.frozen⟩
  refine ⟨K,H.restore (S:=K) (p.add q) ?_⟩
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· + ·) (hp a ha hy) (hq a ha hy)
theorem Tests.mul (h : P.Tests F) (k : P.Tests G) : P.Tests (F * G) := by
  filter_upwards [P.site,h,k] with δ h hf hg
  obtain ⟨H,_⟩ := h
  obtain ⟨S,hS⟩ := hf
  obtain ⟨T,hT⟩ := hg
  obtain ⟨p,hp⟩ := H.equivalent.mp hS
  obtain ⟨q,hq⟩ := H.equivalent.mp hT
  let K : RowFormula n ((ι → ℂ)) := ⟨S.live * T.live,S.frozen * T.frozen⟩
  refine ⟨K,H.restore (S:=K) (p.mul q) ?_⟩
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· * ·) (hp a ha hy) (hq a ha hy)
public def ring (P : L.Sight bg y i) : Subring (Point n (ι → ℂ) → ℂ) where
  carrier := {F | P.Tests F}
  one_mem' := Tests.constant P 1
  zero_mem' := Tests.constant P 0
  add_mem' := Tests.add
  mul_mem' := Tests.mul
  neg_mem' := by
    intro f hf
    rw [show -f = (fun _ : (Point n (ι → ℂ)) => (-1:ℂ))*f from funext fun x => (neg_one_mul (f x)).symm]
    exact (Tests.constant P (-1)).mul hf
end Sight
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Sight
section -- module Hilbert16.Flags.SightLimit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Sight
variable {P : L.Sight bg y i} {F : Point n (ι→ℂ) → ℂ} {c : ℂ} {g : ℂ → ℂ}
public def Reaches (P : L.Sight bg y i) (F : (Point n (ι → ℂ) → ℂ)) (c : ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto (F ∘ P.point) (P.region δ) (𝓝 c)
theorem Tests.apply (h : P.Tests F) (hc : P.Reaches F c) (hg : AnalyticAt ℂ g c) :
    P.Tests (g ∘ F) := by
  filter_upwards [P.site,h,hc] with δ h hh ht
  obtain ⟨H,hH⟩ := h
  obtain ⟨S,hs⟩ := hh
  obtain ⟨R,hR⟩ := H.equivalent.mp hs
  let z := Reexpansion.read (fun _ => S.live) (lowerPoint i ∘ P.point)
  have he : F ∘ P.point =ᶠ[P.region δ] z := by
    filter_upwards [hH.exacts,hR] with x hx hr
    exact hr.self_of_nhds _ hx rfl
  have hu := ht.congr' he
  have hG : H.masks.Formula z (fun _ => g) (fun _ => g) :=
    .pure (fun k => ExpJets.at_limit H.masks.large hu hg.restrictScalars.contDiffAt) (hu.eventually hg.eventually_analyticAt)
  let K : RowFormula n ((ι → ℂ)) := ⟨g ∘ S.live,fun a => g ∘ S.frozen a⟩
  refine ⟨K,H.restore (S:=K) (hG.comp R) ?_⟩
  exact hR.mono fun _ h => h.mono fun _ ht a ha hy => congrArg g (ht a ha hy)
theorem Tests.inverse (h : P.Tests F) (hc : P.Reaches F c) (hn : c ≠ 0) :
    P.Tests F⁻¹ :=
  h.apply hc (analyticAt_id.inv hn)
end Sight
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SightLimit
section -- module Hilbert16.Flags.Register
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
public structure Register (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι → ℝ) where
  active : ∀ i,Set (L.Sight bg y i)
  edge : ℕ → Set (Junction n (ι→ℂ))
namespace Register
variable (C : L.Register bg y) {F : Point n (ι→ℂ) → ℂ} {q : ℕ}
public def panel : Panels n ((ι → ℂ)) where
  casesAt := C.edge
  fields := fun q => ⨅ i,⨅ (_:i.val+1=q),⨅ s ∈ C.active i,s.ring
  scalar := by
    intro q z
    simp only [Subring.mem_iInf]
    exact fun i _ s _ => Sight.Tests.constant s z
theorem fields_iff : F ∈ C.panel.fields q ↔ ∀ (i : Fin (n+1)),i.val+1=q → ∀ s ∈ C.active i,s.Tests F := by
  simp only [panel,Subring.mem_iInf];rfl
theorem fields_zero : F ∈ C.panel.fields 0 := C.fields_iff.mpr fun _ h => by omega
theorem fields_at : F ∈ C.panel.fields (i.val+1) ↔ ∀ s ∈ C.active i,s.Tests F := by
  rw [fields_iff]
  exact ⟨fun h => h i rfl,fun h k hk => (Fin.ext (Nat.succ.inj hk)).symm ▸ h⟩
theorem mono {D : L.Register bg y} (h : ∀ i,D.active i ⊆ C.active i) :
    C.panel.fields q ≤ D.panel.fields q :=
  fun _ hm => D.fields_iff.mpr fun i hi s hs => (C.fields_iff.mp hm) i hi s (h i hs)
theorem sense (h : F ∈ C.panel.fields q) (v : (Point n (ι → ℂ))) : Response.sense L bg v F ∈ C.panel.fields q :=
  C.fields_iff.mpr fun i hi s hs => ((C.fields_iff.mp h) i hi s hs).sense v
public def Reaches (i : Fin (n+1)) (F : (Point n (ι → ℂ) → ℂ)) (a : ℂ) := ∀ s ∈ C.active i,s.Reaches F a
theorem operation {a : ℂ} {g : ℂ → ℂ} (h : F ∈ C.panel.fields (i.val+1))
    (ht : C.Reaches i F a) (ha : AnalyticAt ℂ g a) : g ∘ F ∈ C.panel.fields (i.val+1) :=
  C.fields_at.mpr fun s hs => (C.fields_at.mp h s hs).apply (ht s hs) ha
end Register
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Register
section -- module Hilbert16.Flags.FirstRegister
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Register
variable (L bg y M)
public def first : L.Register bg y where
  active i := {s | ∀ F,L.FrozenOn M y bg i F → s.Tests F}
  edge q := {j | ∃ i : Fin (n+1),i.val = q ∧ j.after =ᶠ[j.l] j.before ∧
    j.phase =ᶠ[j.l] coord i ∘ j.before ∧ ∃ side,Tendsto j.before j.l (L.sampleBorder y bg i side)}
variable {L bg y M} {q : ℕ} {J : Set (ι→ℂ)} {h : q+1 ≤ n+1}
    {D : Tree n (ι→ℂ) (q+1)}
theorem first_crossing (hd : L.BorderTree y bg D h) (j : Junction n ((ι → ℂ))) (hj : j ∈ (first L M bg y).edge q) :
    j.crosses D := by
  obtain ⟨i,hi,hx,hz,s,hb⟩ := hj
  have he : i = top h := Fin.ext hi
  subst i
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  obtain ⟨C,hC⟩ := hd.1 s d
  refine ⟨C,?_⟩
  filter_upwards [hx,hz,hb.eventually hC] with z hx hz hC
  have he : Tree.crossingError j.before j.after j.phase D d z = sideTail (top h) D d (j.before z) := by
    have hh := congrFun (crossing_sideTail j.before D (top h) d) z
    simp only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
      Expansion.weight,hx,hz] at *
    exact hh
  change ‖Tree.crossingError _ _ _ _ _ z‖ ≤ Real.exp (C-d*(j.phase z).re)
  rw [he,hz]; exact hC
end Register
variable {q : ℕ} {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) q} {h : q ≤ n+1}
theorem TargetTree.register (hd : L.TargetTree M y bg J D h) :
    (Register.first L M bg y).panel.Fits J D := by
  induction q with
  | zero => exact ⟨hd.legal,Register.fields_zero _⟩
  | succ q ih =>
    refine ⟨hd.legal,?_,Register.first_crossing (M:=M) hd.border,fun t => (ih (hd.next t)).checked⟩
    exact (Register.fields_at _ (i:=top h)).mpr fun s hs => hs D.root hd.frozen.1
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FirstRegister
section -- module Hilbert16.Flags.SightCompact
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Sight
variable {P : L.Sight bg y i} {F : Point n (ι→ℂ) → ℂ} {g : ℂ → ℂ} {S : Set ℂ}
public def Inside (P : L.Sight bg y i) (F : (Point n (ι → ℂ) → ℂ)) (S : Set ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in P.region δ,F (P.point z) ∈ K
theorem Tests.operate (h : P.Tests F) (hc : P.Inside F S) (hg : AnalyticOnNhd ℂ g S) :
    P.Tests (g ∘ F) := by
  filter_upwards [P.site,h,hc] with δ h hh ht
  obtain ⟨H,hH⟩ := h
  obtain ⟨R,hs⟩ := hh
  obtain ⟨K,hK,ha,ht⟩ := ht
  obtain ⟨hF,hR⟩ := H.equivalent.mp hs
  let z := Reexpansion.read (fun _ => R.live) (lowerPoint i ∘ P.point)
  have hv : ∀ᶠ t in P.region δ,z t ∈ K := by
    filter_upwards [hH.exacts,hR,ht] with x hx hr ht
    rwa [hr.self_of_nhds _ hx rfl] at ht
  have he : ∀ᶠ x in P.region δ,AnalyticAt ℂ g (z x) := hv.mono fun _ h => hg _ (hK h)
  have hG : H.masks.Formula z (fun _ => g) (fun _ => g) := by
    refine .pure (fun k => ⟨he.mono fun _ he => he.restrictScalars.contDiffAt,fun j _ => ?_⟩) he
    have hC : ContinuousOn (iteratedFDeriv ℝ j g) K := fun a h =>
      (((hg a (hK h)).restrictScalars.contDiffAt (n:=j)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
    obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn hC
    exact ExpBound.bounded H.masks.large (hv.mono fun _ h => hC _ h)
  let V : RowFormula n ((ι → ℂ)) := ⟨g ∘ R.live,fun a => g ∘ R.frozen a⟩
  exact ⟨V,H.restore (S:=V) (hG.comp hF) (hR.mono fun _ h => h.mono fun _ ht a ha hy => congrArg g (ht a ha hy))⟩
end Sight
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SightCompact
section -- module Hilbert16.Flags.RegisterInverse
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Register
variable (C : L.Register bg y) (S : Set ℂ) {q : ℕ} {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) q}
public def Inside : {q : ℕ} → Tree n (ι→ℂ) q → Prop
  | 0,_ => True
  | q+1,D => (∀ (i : Fin (n+1)),i.val = q → ∀ s ∈ C.active i,s.Inside D.root S) ∧
      (∀ j ∈ C.edge q,∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in j.l,(D.next 0).root (j.after z) ∈ K) ∧
      Inside (D.next 0)
variable {C S}
public def single : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)
theorem Inside.operands (h : C.Inside S D) (hd : C.panel.Fits J D) :
    C.panel.Operands (single '' S) (fun _ : Unit => D) := by
  induction q with
  | zero => exact fun _ _ => C.fields_zero
  | succ q ih =>
    refine ⟨fun g hg => ?_,fun j hj => ?_,ih h.2.2 (hd.next 0)⟩
    · refine C.fields_iff.mpr fun i hi s hs => ?_
      have he := (C.fields_iff.mp hd.root) i hi s hs
      have ht : AnalyticOnNhd ℂ (g ∘ single) S :=
        fun t ht => (hg _ (mem_image_of_mem _ ht)).comp (single.analyticAt _)
      exact he.operate (h.1 i (Nat.succ.inj hi) s hs) ht
    obtain ⟨K,hK,ha,he⟩ := h.2.1 j hj
    exact ⟨_,image_mono hK,ha.image single.continuous,he.mono fun _ hx => mem_image_of_mem single hx⟩
theorem Inside.apply (h : C.Inside S D) (hd : C.panel.Fits J D) (hc : D.Clean)
    (ht : MapsTo D.centerValue J S) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g S) :
    ∃ E : Tree n ((ι → ℂ)) q,C.panel.Fits J E ∧ E.Clean ∧ E.root = g ∘ D.root ∧ E.centerValue = g ∘ D.centerValue := by
  let p : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  let T := fun _ : Unit => D
  have hT : MapsTo (Tree.tipFeed T) J (single '' S) := by
    intro y hy
    rw [Tree.center_feed]
    exact mem_image_of_mem single (ht hy)
  have hp : AnalyticOnNhd ℂ (g ∘ p) (single '' S) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hg _ hz).comp_of_eq (p.analyticAt _) rfl
  have hu := Panels.Fits.operation (D:=T) (fun _ => hd) (fun _ => hc) hT (h.operands hd) hp
  refine ⟨_,hu,Tree.operation_clean ..,?_,?_⟩
  · rw [Tree.operation_root];rfl
  ext z
  rw [Tree.center_operation,comp_apply,Tree.center_feed]
  rfl
theorem Inside.inverse (h : C.Inside {z | z ≠ 0} D) (hd : C.panel.Fits J D) (hc : D.Clean)
    (ht : ∀ z ∈ J,D.centerValue z ≠ 0) :
    (D.root)⁻¹ ∈ C.panel.ring J q := by
  obtain ⟨E,hE,_,he,_⟩ := h.apply hd hc ht (g:=Inv.inv) (fun _ h => analyticAt_id.inv h)
  exact ⟨E,hE,he⟩
end Register
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.RegisterInverse
section -- module Hilbert16.Flags.GraphTangent
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
public structure GraphTangent (n : ℕ) (ι : Type) where
  tip : (ι → ℂ) → ι → ℂ
  row : ℕ → ι → Point n (ι→ℂ) → ℂ
namespace GraphTangent
variable (T : GraphTangent n ι) (L bg) {q : ℕ} {K : Set (ι → ℂ)}
public def atTip (g : ((ι → ℂ)) → ℂ) (y : ((ι → ℂ))) := fderiv ℂ g y (T.tip y)
public def sense : ℕ → ((Point n (ι → ℂ) → ℂ)) → (Point n (ι → ℂ) → ℂ)
  | 0,G => fun a => T.atTip (fun y => G (a.1,y)) a.2
  | q+1,G => ∑ k,T.row q k * Response.sense L bg (0,Pi.single k 1) G
theorem zero (q) : T.sense L bg q 0 = 0 := by
  cases q with
  | zero => ext; simp [sense,atTip]
  | succ q => simp only [sense,Response.sense_zero,mul_zero,Finset.sum_const_zero]
variable {T L bg} {C : L.Register bg y}
theorem terminal (ht : AnalyticOnNhd ℂ T.tip K) :
    C.panel.Differentiates K (T.sense L bg) T.atTip 0 := by
  intro D hD
  cases D with
  | pair F =>
    let V : Tree n ((ι → ℂ)) 0 := .pair fun σ => T.atTip (F σ)
    have hV : V.Legal K := by
      intro σ z hz
      exact (((hD.legal σ z hz).fderiv.contDiffAt (n:=⊤)).clm_apply (ht z hz).contDiffAt).analyticAt
    refine ⟨V,⟨hV,C.fields_zero⟩,rfl,fun hc => ⟨?_,rfl,trivial⟩⟩
    exact congrArg T.atTip hc
theorem stable (h : ∀ k,T.row q k ∈ C.panel.fields (q+1)) {F : Point n (ι→ℂ) → ℂ}
    (hf : F ∈ C.panel.fields (q+1)) : T.sense L bg (q+1) F ∈ C.panel.fields (q+1) := by
  refine (C.panel.fields _).sum_mem fun k _ => (C.panel.fields _).mul_mem (h k) (C.sense hf _)
end GraphTangent
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.GraphTangent
section -- module Hilbert16.Flags.PositiveRing
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable {P : Panels n Y} {F : Point n Y → ℂ}
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.of_clean (h : D.Clean) : PositiveRow D := by
  cases q with
  | zero => trivial
  | succ q => exact h.1
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.sum {I : Type} (s : Finset I) {D : I → Tree n Y q}
    (h : ∀ i ∈ s,PositiveRow (D i)) : PositiveRow (Tree.sum s D) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro t ht
    obtain ⟨i,hi,hv⟩ := (Support.mem_unions _ _ _).mp ht
    exact h i hi hv
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.product (h : PositiveRow D) (k : PositiveRow E) : PositiveRow (D.product E) := by
  cases q with
  | zero => trivial
  | succ q =>
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact add_nonneg (h hu) (k hv)
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem PositiveRow.constant (z : ℂ) : PositiveRow (Panels.constant n Y z q) := by
  cases q with
  | zero => trivial
  | succ q => rintro t rfl;exact le_rfl
public def uncharged (P : Panels n Y) (J : Set Y) (q : ℕ) : Subring ((Point n Y) → ℂ) where
  carrier := {f | ∃ D : Tree n Y q,P.Fits J D ∧ PositiveRow D ∧ D.root = f}
  zero_mem' := ⟨0,Fits.zero,PositiveRow.of_clean Tree.clean_zero,Tree.zero_root⟩
  one_mem' := ⟨constant n Y 1 q,Fits.constant 1,PositiveRow.constant _,constant_root 1⟩
  add_mem' := by
    rintro f g ⟨D,h,u,rfl⟩ ⟨E,k,v,rfl⟩
    exact ⟨_,h.plus k,PositiveRow.sum _ (by intro i _;cases i <;> assumption),Tree.plus_root ..⟩
  mul_mem' := by
    rintro f g ⟨D,h,u,rfl⟩ ⟨E,k,v,rfl⟩
    exact ⟨_,h.product k,u.product v,Tree.product_root ..⟩
  neg_mem' := by
    rintro f ⟨D,h,u,rfl⟩
    refine ⟨_,(Fits.constant (-1)).product h,(PositiveRow.constant _).product u,?_⟩
    rw [Tree.product_root,constant_root]
    ext; simp
lemma Fits.uncharged (h : P.Fits J D) (hc : D.Clean) : D.root ∈ P.uncharged J q :=
  ⟨D,h,.of_clean hc,rfl⟩
theorem Transports.uncharged {Q : Panels n Y} {K : Set Y} (h : P.Transports Q J K q) :
    P.uncharged J q ≤ Q.uncharged K q := by
  rintro _ ⟨D,hD,hd,rfl⟩
  obtain ⟨E,hE,he,hv,_⟩ := h D hD
  exact ⟨E,hE,hv hd,he⟩
theorem uncharged_fields (P : Panels n Y) (J : Set Y) (q : ℕ) :
    P.uncharged J q ≤ P.fields q := by
  rintro _ ⟨D,hD,_,rfl⟩;exact hD.root
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.PositiveRing
section -- module Hilbert16.Flags.VelocityFront
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open Panels
open scoped Classical
variable {q : ℕ} (h : q+1 ≤ n+1) (L bg)
    (v : Point n (ι→ℂ)) (j : Fin (n+1))
omit [Fintype ι] in
theorem scaleAtom_front (hj : j.val ≤ q) (hd : L.dep j) :
    PositiveRow (L.scaleAtom bg h j) := by
  have he : (L.velocityExponent h j).head = 0 := by
    change -L.coeff j (down h 0) = 0
    have hu : L.coeff j (down h 0) = 0 := by
      by_contra ht
      have hv := (L.coeff_le_child ht).trans_lt (L.child_lt hd)
      change (down h 0).val < j.val at hv
      simp only [down_val,Fin.val_zero] at hv
      omega
    rw [hu,neg_zero]
  rintro _ ⟨_,rfl⟩
  exact he.ge
theorem velocityTree_front (hj : j.val ≤ q) :
    PositiveRow (L.velocityTree bg v h j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [velocityTree]
    split
    · rename_i hd
      refine (L.scaleAtom_front bg h j hj hd).product (PositiveRow.sum _ ?_)
      intro t _
      cases t
      · exact .of_clean (Tree.clean_atom _ le_rfl _)
      refine PositiveRow.sum _ fun k _ => (PositiveRow.of_clean (Tree.clean_atom _ le_rfl _)).product ?_
      split
      · rename_i hh;exact ih k hh (by omega)
      exact .of_clean Tree.clean_zero
    exact .of_clean (Tree.clean_atom _ le_rfl _)
variable {L bg}
theorem Register.velocity [l.NeBot] {J : Set (ι→ℂ)} (hc : L.FreezeContext M y bg) (hJ : J ∈ 𝓝 (lift y))
    (hg : ∀ k,L.dep k → AnalyticOnNhd ℂ (bg k) J) (hj : j.val ≤ q) :
    (L.velocityTree bg v h j).root ∈ (Register.first L M bg y).panel.uncharged J (q+1) :=
  ⟨_,((L.velocityTree_built bg v h hg j).targetTree hc hJ).register,L.velocityTree_front bg h v j hj,rfl⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.VelocityFront
section -- module Hilbert16.Flags.RegisterSpeed
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace GraphTangent
variable (T : GraphTangent n ι) (L bg)
    {q : ℕ} {J : Set (ι → ℂ)}
public def chargeSpeed (h : q+1 ≤ n+1) : (Point n (ι → ℂ) → ℂ) :=
  ∑ k,T.row q k * (L.velocityTree bg (0,Pi.single k 1) h (top h)).root
public def Charged (C : L.Register bg y) (J : Set (ι→ℂ)) :=
  ∀ (q : ℕ) (h : q+1 ≤ n+1) k,(L.velocityTree bg (0,Pi.single k 1) h (top h)).root ∈ C.panel.uncharged J (q+1)
public def Regular (C : L.Register bg y) (J : Set (ι→ℂ)) :=
  AnalyticOnNhd ℂ T.tip J ∧ ∀ q ≤ n,∀ k,T.row q k ∈ C.panel.uncharged J (q+1)
variable {T L bg} {C R : L.Register bg y} {K : Set (ι → ℂ)}
lemma Charged.transfer (h : Charged L bg C J)
    (hc : ∀ k ≤ n+1,C.panel.Transports R.panel J K k) : Charged L bg R K :=
  fun q hq k => (hc _ hq).uncharged (h q hq k)
theorem Regular.speed (h : T.Regular L bg C J) (hc : Charged L bg C J) (hq : q+1 ≤ n+1) :
    T.chargeSpeed L bg hq ∈ C.panel.uncharged J (q+1) :=
  (C.panel.uncharged J _).sum_mem fun k _ =>
    (C.panel.uncharged J _).mul_mem (h.2 _ (by omega) k) (hc _ hq k)
theorem Regular.differentiate (h : T.Regular L bg C J) (hc : Charged L bg C J) (hq : q ≤ n+1)
    (hr : ∀ s (hs : s+1 ≤ n+1) (E : Tree n ((ι → ℂ)) (s+1)),E.root = T.chargeSpeed L bg hs →
      ∀ p ∈ C.edge s,∀ D : Tree n ((ι → ℂ)) (s+1),C.panel.Fits J D → ∃ b,∀ᶠ a in atTop,
        Nonempty (Perturb p.large p.before p.after D E (T.sense L bg (s+1) D.root)
          (fun t => T.sense L bg s (D.next t).root) b a)) :
    C.panel.Differentiates J (T.sense L bg) T.atTip q := by
  apply Panels.differentiate (terminal h.1)
  intro s hs
  have hv : s+1 ≤ n+1 := by omega
  obtain ⟨E,he,hE,hu⟩ := h.speed hc hv
  refine ⟨E,hE,he,T.zero L bg s,?_,hr s hv E hu⟩
  rintro _ ⟨D,hD,rfl⟩
  exact stable (fun k => Panels.uncharged_fields _ _ _ (h.2 s (by omega) k)) hD.root
end GraphTangent
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.RegisterSpeed
section -- module Hilbert16.Flags.Constrain
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace GraphTangent
variable (L bg) (T V : GraphTangent n ι) (D : Tree n (ι→ℂ) (n+1))
    {C R : L.Register bg y} {J K : Set (ι→ℂ)} {q : ℕ}
public def partialRow (q : ℕ) := T.sense L bg q (D.centralBranch q).root
public def partialTip := T.atTip D.centerValue
public structure Slopes (C : L.Register bg y) (J : Set (ι→ℂ)) : Prop where
  tip : AnalyticOnNhd ℂ (T.partialTip D) J
  row : ∀ q ≤ n+1,T.partialRow L bg D q ∈ C.panel.uncharged J q
public structure UnitSlopes (C : L.Register bg y) (J : Set (ι→ℂ)) : Prop where
  tip : ∀ y ∈ J,T.partialTip D y ≠ 0
  row : ∀ q ≤ n+1,(T.partialRow L bg D q)⁻¹ ∈ C.panel.uncharged J q
public def constrain : GraphTangent n ι where
  tip := fun y => T.tip y - (T.partialTip D y * (V.partialTip D y)⁻¹) • V.tip y
  row := fun q j => T.row q j - (T.partialRow L bg D (q+1) * (V.partialRow L bg D (q+1))⁻¹) * V.row q j
variable {T V D L bg}
theorem Regular.constrain (ht : T.Regular L bg C J) (hv : V.Regular L bg C J)
    (hs : T.Slopes L bg D C J) (hr : V.Slopes L bg D C J) (hi : V.UnitSlopes L bg D C J)
    (hk : K ⊆ J) (hx : ∀ q ≤ n+1,C.panel.Transports R.panel J K q) :
    (T.constrain L bg V D).Regular L bg R K := by
  refine ⟨fun z hz => ?_,fun q hq j => ?_⟩
  · have hy := hk hz
    exact (ht.1 z hy).sub (((hs.tip z hy).mul ((hr.tip z hy).inv (hi.tip z hy))).smul (hv.1 z hy))
  have hb : q+1 ≤ n+1 := by omega
  let A := C.panel.uncharged J (q+1)
  exact (hx _ hb).uncharged (A.sub_mem (ht.2 q hq j)
    (A.mul_mem (A.mul_mem (hs.row _ hb) (hi.row _ hb)) (hv.2 q hq j)))
theorem carry (h : ∀ q ≤ n+1,C.panel.Differentiates J (V.sense L bg) V.atTip q)
    (hd : C.panel.Fits J D) (hc : D.Clean) (hi : V.UnitSlopes L bg D C J) (hk : K ⊆ J)
    (hu : ∀ i,R.active i ⊆ C.active i)
    (hp : ∀ s ≤ n,∀ p ∈ R.edge s,∃ a : C.panel.Trial J s (V.sense L bg) p,a.simple (D.centralBranch (s+1))) :
    ∀ q ≤ n+1,C.panel.Transports R.panel J K q := by
  intro q hq
  refine Panels.carry hk (fun _ _ => C.mono hu) fun s hs => ?_
  have ht : s+1 ≤ n+1 := by omega
  have hx : s ≤ n+1 := by omega
  refine Panels.interface_of_trials (U:=D.centralBranch (s+1)) (h s hx) (Tree.branch_fits hd ht)
    (hc.branch ht) ?_ (hp s (by omega))
  rw [D.centralBranch_next ht]
  obtain ⟨E,hX,_,he⟩ := hi.row s hx
  exact ⟨E,hX,he⟩
end GraphTangent
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Constrain
section -- module Hilbert16.Flags.SlopeUnit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace GraphTangent
variable (L bg) (T V : GraphTangent n ι) (D : Tree n (ι→ℂ) (n+1))
    {C R : L.Register bg y} {J K : Set (ι→ℂ)} {q : ℕ}
public structure Derivative (C : L.Register bg y) (J : Set (ι→ℂ)) where
  tree : Tree n (ι→ℂ) (n+1)
  fits : C.panel.Fits J tree
  clean : tree.Clean
  tip : tree.centerValue = T.partialTip D
  rows : ∀ q ≤ n+1,(tree.centralBranch q).root = T.partialRow L bg D q
variable {L bg T D}
theorem derivative (h : C.panel.Differentiates J (T.sense L bg) T.atTip (n+1))
    (hd : C.panel.Fits J D) (hc : D.Clean) : Nonempty (T.Derivative L bg D C J) := by
  obtain ⟨E,hE,he,ht⟩ := h D hd
  obtain ⟨hg,hv,hr⟩ := ht hc
  exact ⟨E,hE,hg,hv,fun _ hk => hr.branch he hk⟩
variable (H : T.Derivative L bg D C J)
include H in
theorem Derivative.slopes : T.Slopes L bg D C J := by
  constructor
  · rw [← H.tip,Tree.center_array]
    exact H.fits.legal.analytic_array _
  intro q hq
  rw [← H.rows q hq]
  exact (Tree.branch_fits H.fits hq).uncharged (H.clean.branch hq)
lemma inside_branch {s : ℕ} {S : Set ℂ} {E : Tree n (ι→ℂ) s}
    (ht : C.Inside S E) (hq : q ≤ s) : C.Inside S (E.centralBranch q) := by
  induction s with
  | zero =>
    have : q=0 := by omega
    subst q;rwa [Tree.centralBranch_self]
  | succ s ih =>
    by_cases he : q=s+1
    · subst q;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step E (by omega)]
    exact ih ht.2.2 (by omega)
theorem Derivative.unit (ht : ∀ x ∈ J,T.partialTip D x ≠ 0)
    (hh : C.Inside {z | z ≠ 0} H.tree) : T.UnitSlopes L bg D C J := by
  refine ⟨ht,fun q hq => ?_⟩
  rw [← H.rows q hq]
  have hu : MapsTo (H.tree.centralBranch q).centerValue J {z | z ≠ 0} := by
    rw [Tree.centralBranch_value _ hq,H.tip]
    exact ht
  obtain ⟨E,hE,hc,he,_⟩ := (inside_branch hh hq).apply (Tree.branch_fits H.fits hq)
    (H.clean.branch hq) hu (g:=Inv.inv) (fun _ h => analyticAt_id.inv h)
  exact ⟨E,hE,.of_clean hc,he⟩
end GraphTangent
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.SlopeUnit
section -- module Hilbert16.Flags.ProjectSlope
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
namespace GraphTangent
variable (L bg) (T V : GraphTangent n ι) (D : Tree n (ι→ℂ) (n+1))
    {C R : L.Register bg y} {J K : Set (ι→ℂ)} {q : ℕ}
open Spectrum Grade
variable {I : Type} [Fintype I] (S : I → GraphTangent n ι) (q : ℕ) (x : β → Point n (ι→ℂ))
  (z : β → ℂ) (hz : Tendsto (Complex.re ∘ z) m atTop)
  (a : I → β → ℂ) (b : β → ℂ) (e : ι → β → ℂ)
public def velocities (j : ι) := T.row q j ∘ x
public def readings (j : ι) := Response.sense L bg (0,Pi.single j 1) (D.centralBranch (q+1)).root ∘ x
theorem partialRow_dot : T.partialRow L bg D (q+1) ∘ x =
    dot (T.velocities q x) (readings L bg D q x) := by
  ext; simp [partialRow,sense,velocities,readings,dot]
theorem constrain_velocities (j : ι) :
    (T.constrain L bg V D).velocities q x j = restrictSlope (T.velocities q x) (V.velocities q x)
      (readings L bg D q x) (V.partialRow L bg D (q+1) ∘ x)⁻¹ j := by
  rw [restrictSlope,← partialRow_dot]
  rfl
variable {L bg z V D S q x}
theorem project (hn : ∀ᶠ r in m,V.partialRow L bg D (q+1) (x r) ≠ 0)
    (hk : ((valueGrade hz)).Priced (V.partialRow L bg D (q+1) ∘ x)⁻¹)
    (hv : ∀ j,((valueGrade hz)).Priced (V.velocities q x j))
    (hr : ∀ j,((valueGrade hz)).Priced (readings L bg D q x j))
    (he : dot e (readings L bg D q x) ∈ ((valueGrade hz)).flat)
    (ht : ∀ j,e j-(∑ i,a i*(S i).velocities q x j)-b*V.velocities q x j ∈ ((valueGrade hz)).flat) :
    ∀ j,e j-∑ i,a i*((S i).constrain L bg V D).velocities q x j ∈ ((valueGrade hz)).flat := by
  let t := V.partialRow L bg D (q+1) ∘ x
  have h : b*(1-dot (V.velocities q x) (readings L bg D q x)*t⁻¹) ∈ ((valueGrade hz)).flat := by
    rw [← partialRow_dot]
    intro c;apply Implicit.Rate.zero
    filter_upwards [hn] with r h
    change b r*(1-t r*(t r)⁻¹)=0
    rw [mul_inv_cancel₀ (show t r ≠ 0 from h),sub_self,mul_zero]
  have h₁ := Grade.restrict_flat a b (fun i => (S i).velocities q x) _ _ _ e hk hv hr h he ht
  intro j
  simp only [constrain_velocities]
  exact h₁.2 j
end GraphTangent
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProjectSlope
section -- module Hilbert16.Flags.SlopeRate
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
namespace Panels
variable {P : Panels n Y} {f : Point n Y → ℂ} {p : Junction n Y}
theorem uncharged_slow (hp : p ∈ P.casesAt q) (hf : f ∈ P.uncharged J (q+1)) :
    Implicit.Rate p.l (Complex.re ∘ p.phase) 0 (f ∘ p.before) := by
  obtain ⟨D,hD,hd,rfl⟩ := hf
  intro a ha
  let d := a/2
  have he : D.support.cut d = ∅ := by
    ext t
    simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
    exact fun ht => (show d < 0 by dsimp [d];linarith).not_ge ((hd ht.1).trans ht.2)
  have hh := hD.checked.2.1 p hp d
  simp only [he,Finset.sum_empty,sub_zero] at hh
  exact hh.absorb p.large (by unfold d;linarith)
end Panels
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SlopeRate
section -- module Hilbert16.Flags.ProfileRows
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
open GraphTangent
public inductive Profile (n : ℕ) (ι : Type) where
  | empty
  | step (old : Profile n ι) (dir : ι → ℂ) (eqn : Tree n (ι→ℂ) (n+1))
namespace Profile
variable (L bg)
public def motion : Profile n ι → (ι → ℂ) → GraphTangent n ι
  | .empty,w => ⟨fun _ => w,fun _ j _ => w j⟩
  | .step P v D,w => (motion P w).constrain L bg (motion P v) D
public def solves (q : ℕ) (x : (Point n (ι → ℂ))) : Profile n ι → Prop
  | .empty => True
  | .step P _ D => solves q x P ∧ (D.centralBranch q).root x = 0
public def offsets : Profile n ι → Set (ι → ℂ)
  | .empty => {0}
  | .step P v _ => {w | ∃ c : ℂ,w-c • v ∈ offsets P}
public def valid (P : Profile n ι) (C : L.Register bg y) (J : Set (ι→ℂ)) :=
  Charged L bg C J ∧ ∀ w,(P.motion L bg w).Regular L bg C J
variable {L bg} {C R : L.Register bg y} {J K : Set (ι→ℂ)}
    {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
theorem empty_valid (h : Charged L bg C J) : empty.valid L bg C J := by
  refine ⟨h,fun w => ⟨fun _ _ => analyticAt_const,fun q _ j => ?_⟩⟩
  exact ⟨_,Panels.Fits.constant _,Panels.PositiveRow.constant _,Panels.constant_root (w j)⟩
theorem valid.step (h : P.valid L bg C J) (hd : C.panel.Fits J D) (hc : D.Clean) (hk : K ⊆ J)
    (hu : ∀ w,C.panel.Differentiates J ((P.motion L bg w).sense L bg) (P.motion L bg w).atTip (n+1))
    (hi : (P.motion L bg v).UnitSlopes L bg D C J)
    (ht : ∀ q ≤ n+1,C.panel.Transports R.panel J K q) : (P.step v D).valid L bg R K := by
  have hp (w) := (GraphTangent.derivative (hu w) hd hc).some.slopes
  exact ⟨h.1.transfer ht,fun w => (h.2 w).constrain (h.2 v) (hp w) (hp v) hi hk ht⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileRows
section -- module Hilbert16.Flags.ProfileOffsets
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
namespace Profile
omit [Fintype ι] in
theorem offset_subspace (P : Profile n ι) : ∃ S : Submodule ℂ ((ι → ℂ)),(S : Set ((ι → ℂ))) = P.offsets := by
  induction P with
  | empty => exact ⟨⊥,rfl⟩
  | step P v D ih =>
    obtain ⟨S,h⟩ := ih
    refine ⟨S ⊔ Submodule.span ℂ {v},?_⟩
    ext x
    change x ∈ S ⊔ Submodule.span ℂ {v} ↔ ∃ c : ℂ,x-c • v ∈ P.offsets
    rw [Submodule.mem_sup,← h]
    constructor
    · rintro ⟨w,hw,z,hz,rfl⟩
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨c,by rwa [add_sub_cancel_right]⟩
    rintro ⟨c,hc⟩
    exact ⟨_,hc,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel ..⟩
theorem deriv_offset {P : Profile n ι} {F : ℝ → ι → ℂ} {a : ℝ} {w : ι → ℂ}
    (h : HasDerivAt F w a) (hm : ∀ᶠ x in 𝓝 a,F x ∈ P.offsets) : w ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs] at hm ⊢
  refine S.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope ?_
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with x hx
  rw [slope_def_module]
  exact (S.restrictScalars ℝ).smul_mem _ (S.sub_mem hx hm.self_of_nhds)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileOffsets
section -- module Hilbert16.Flags.ProfileRoot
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
variable (P L bg q)
public def point (x : (Point n (ι → ℂ))) (a : ((ι → ℂ))) := L.rebuild bg (x.1,a)
public def Root (x : (Point n (ι → ℂ))) (a : ((ι → ℂ))) :=
  a-x.2 ∈ P.offsets ∧ P.solves q (point L bg x a)
public def restore (x : (Point n (ι → ℂ))) := x.2 + nearestZero (fun w : ((ι → ℂ)) => if P.Root L bg q x (x.2+w) then 0 else (1:ℕ))
public def shift (v : ((ι → ℂ))) (x : (Point n (ι → ℂ))) (c : ℂ) : (Point n (ι → ℂ)) := (x.1,x.2+c • v)
public structure Section (u : (Point n (ι → ℂ))) (b : ((ι → ℂ))) (s : (Point n (ι → ℂ)) → ((ι → ℂ))) : Prop where
  base : s u = b
  continuous : ContinuousAt s u
  graph : ∀ᶠ p in 𝓝 (u,b),P.Root L bg q p.1 p.2 ↔ p.2 = s p.1
variable {P L bg q}
omit [Fintype ι] in
theorem Section.here (h : P.Section L bg q u b s) : P.Root L bg q u b :=
  h.graph.self_of_nhds.mpr h.base.symm
omit [Fintype ι] in
theorem Section.near (h : P.Section L bg q u b s) : ∀ᶠ x in 𝓝 u,P.Root L bg q x (s x) := by
  have ht : Tendsto (fun x => (x,s x)) (𝓝 u) (𝓝 (u,b)) := h.base ▸ continuousAt_id.prodMk h.continuous
  exact (ht.eventually h.graph).mono fun _ h => h.mpr rfl
theorem Root.restore_eq (h : P.Root L bg q u b)
    (hu : ∀ w,‖w-u.2‖ ≤ ‖b-u.2‖ → P.Root L bg q u w → w = b) : P.restore L bg q u = b := by
  have he : nearestZero (fun w : ((ι → ℂ)) => if P.Root L bg q u (u.2+w) then 0 else (1:ℕ)) = b-u.2 := by
    apply nearestZero_eq le_rfl
    · simp [h]
    intro w hw hz
    have hh : P.Root L bg q u (u.2+w) := by simpa using hz
    rw [eq_sub_iff_add_eq,add_comm];apply hu _ _ hh;simpa using hw
  simp only [restore,he,add_sub_cancel]
omit [Fintype ι] in
theorem Section.empty : (Profile.empty : Profile n ι).Section L bg q u u.2 Prod.snd := by
  refine ⟨rfl,continuousAt_snd,.of_forall fun _ => ?_⟩
  simp only [Root,offsets,mem_singleton_iff,solves,and_true,sub_eq_zero]
theorem shift_analytic (v : ((ι → ℂ))) (p : (Point n (ι → ℂ)) × ℂ) : AnalyticAt ℂ (uncurry (shift v)) p :=
  (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileRoot
section -- module Hilbert16.Flags.ProfileSplit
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
omit [Fintype ι] in
theorem offset_zero (P : Profile n ι) : 0 ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs];exact S.zero_mem
omit [Fintype ι] in
theorem offset_add {a b : ι→ℂ} (ha : a ∈ P.offsets) (hb : b ∈ P.offsets) : a+b ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs] at ha hb ⊢;exact S.add_mem ha hb
omit [Fintype ι] in
theorem offset_sub {a b : ι→ℂ} (ha : a ∈ P.offsets) (hb : b ∈ P.offsets) : a-b ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs] at ha hb ⊢;exact S.sub_mem ha hb
theorem offset_split (P : Profile n ι) (v : ι→ℂ) (D : Tree n (ι→ℂ) (n+1)) :
    ∃ A : ((ι → ℂ)) →L[ℂ] ℂ,∀ w ∈ (P.step v D).offsets,w-A w • v ∈ P.offsets := by
  obtain ⟨S,hS⟩ := P.offset_subspace
  by_cases hv : v ∈ S
  · refine ⟨0,fun w ⟨a,ha⟩ => ?_⟩
    rw [← hS] at ha ⊢
    simpa using S.add_mem ha (S.smul_mem a hv)
  have he : S.mkQ v ≠ 0 := by
    rwa [ne_eq,← LinearMap.mem_ker,Submodule.ker_mkQ]
  obtain ⟨F,hF⟩ := Module.Projective.exists_dual_eq_one ℂ he
  let A := (F.comp S.mkQ).toContinuousLinearMap
  refine ⟨A,fun w ⟨a,ha⟩ => ?_⟩
  have hu : S.mkQ (w-a • v) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ];rw [← hS] at ha;exact ha
  have hh : A w = a := by
    have ht := congrArg F hu
    rw [map_sub,map_smul,map_sub,map_smul,hF,smul_eq_mul,mul_one,map_zero,sub_eq_zero] at ht
    exact ht
  rwa [hh]
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileSplit
section -- module Hilbert16.Flags.ProfileLocal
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
variable {w : ι→ℂ} {s' : Point n (ι→ℂ) → (ι→ℂ)}
omit [Fintype ι] in
theorem Root.change (h : P.Root L bg q u b) (hw : w-u.2 ∈ P.offsets) : P.Root L bg q (u.1,w) b :=
  ⟨by simpa only [sub_sub_sub_cancel_right] using offset_sub h.1 hw,h.2⟩
omit [Fintype ι] in
theorem Section.congr (h : P.Section L bg q u b s) (he : s' =ᶠ[𝓝 u] s) : P.Section L bg q u b s' := by
  refine ⟨he.eq_of_nhds.trans h.base,h.continuous.congr_of_eventuallyEq he,?_⟩
  filter_upwards [h.graph,continuousAt_fst.tendsto.eventually he] with p hp ht
  rwa [ht]
theorem Section.canonical (h : P.Section L bg q u u.2 s) : P.restore L bg q =ᶠ[𝓝 u] s := by
  obtain ⟨A,hA,B,hB,hg⟩ := mem_nhds_prod_iff.mp h.graph
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hB
  have ha : ∀ᶠ x in 𝓝 u,‖s x-x.2‖+‖x.2-u.2‖ < r := by
    have ht := ((h.continuous.sub continuousAt_snd).norm.add (continuousAt_snd.sub
      (continuousAt_const (y:=u.2))).norm).tendsto
    apply ht.eventually_lt_const
    simpa [h.base] using hr
  filter_upwards [hA,ha,h.near] with x hx ha hz
  refine hz.restore_eq fun z he hh => (hg (a:=(x,z)) ⟨hx,hB ?_⟩).mp hh
  exact (dist_triangle z x.2 u.2).trans_lt (by rw [dist_eq_norm,dist_eq_norm]; linarith)
omit [Fintype ι] in
theorem Section.identical (h : P.Section L bg q u b s)
    (a : β → (Point n (ι → ℂ))) (ha : Tendsto a m (𝓝 u)) (d : β → ((ι → ℂ))) (hb : Tendsto d m (𝓝 b))
    (hz : ∀ᶠ t in m,P.Root L bg q (a t) (d t)) : d =ᶠ[m] s ∘ a :=
  (((ha.prodMk_nhds hb).eventually h.graph).and hz).mono fun _ ht => ht.1.mp ht.2
omit [Fintype ι] in
theorem Section.move (h : P.Section L bg q u b s) (hw : w-u.2 ∈ P.offsets) :
    P.Section L bg q (u.1,w) b (fun x => s (x.1,x.2-(w-u.2))) := by
  let C := fun x : (Point n (ι → ℂ)) => (x.1,x.2-(w-u.2))
  have ht : C (u.1,w) = u := by simp [C]
  have hc : Continuous C := by unfold C;fun_prop
  have hg : Tendsto (fun p : (Point n (ι → ℂ)) × ((ι → ℂ)) => (C p.1,p.2)) (𝓝 ((u.1,w),b)) (𝓝 (u,b)) := by
    simpa only [ht,comp_apply] using ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt (x:=((u.1,w),b)) |>.tendsto
  refine ⟨(congrArg s ht).trans h.base,h.continuous.comp_of_eq hc.continuousAt ht,?_⟩
  filter_upwards [hg.eventually h.graph] with p hp
  change P.Root L bg q p.1 p.2 ↔ p.2 = s (C p.1)
  rw [← hp]
  constructor
  · intro hz;apply hz.change
    simpa using offset_sub P.offset_zero hw
  intro hz;apply hz.change
  simpa [C] using hw
theorem Section.recenter (h : P.Section L bg q u b s) : P.Section L bg q (u.1,b) b (P.restore L bg q) := by
  have hu := h.move h.here.1
  exact hu.congr hu.canonical
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileLocal
section -- module Hilbert16.Flags.ProfileSection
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
public def pivot (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (q : ℕ) (D : Tree n (ι→ℂ) (n+1))
    (v : ι→ℂ) (s : (Point n (ι → ℂ)) → ((ι → ℂ))) (p : (Point n (ι → ℂ)) × ℂ) := (D.centralBranch q).root (point L bg p.1 (s (shift v p.1 p.2)))
variable {c : ℂ} {g : Point n (ι→ℂ) → ℂ}
omit [Fintype ι] in
theorem Root.step (h : P.Root L bg q (shift v u c) b) (hz : (D.centralBranch q).root (point L bg u b) = 0) :
    (P.step v D).Root L bg q u b := by
  exact ⟨⟨c,by rw [sub_sub];exact h.1⟩,h.2,hz⟩
theorem Section.extend (hs : P.Section L bg q (shift v u c) b s)
    (hc : g u = c) (hg : ContinuousAt g u)
    (hk : ∀ᶠ p in 𝓝 (u,c),(pivot L bg q D v s) p = 0 ↔ p.2 = g p.1) :
    (P.step v D).Section L bg q u b (fun x => s (shift v x (g x))) := by
  have ht : Tendsto (fun x => (x,g x)) (𝓝 u) (𝓝 (u,c)) := hc ▸ continuousAt_id.prodMk hg
  have hx := (shift_analytic v (u,c)).continuousAt.tendsto.comp ht
  have hd : ∀ᶠ x in 𝓝 u,(P.step v D).Root L bg q x (s (shift v x (g x))) := by
    filter_upwards [hx.eventually hs.near,ht.eventually hk] with x ha he
    exact ha.step (he.mpr rfl)
  have hb : s (shift v u (g u)) = b := by rw [hc,hs.base]
  have h₀ := hd.self_of_nhds
  rw [hb] at h₀
  obtain ⟨A,hA⟩ := P.offset_split v D
  let d : (Point n (ι → ℂ)) × ((ι → ℂ)) → ((ι → ℂ)) := fun p => (p.2-p.1.2)-(b-u.2)
  let t : (Point n (ι → ℂ)) × ((ι → ℂ)) → ℂ := fun p => c + A (d p)
  have ht' : Tendsto (fun p : (Point n (ι → ℂ)) × ((ι → ℂ)) => (p.1,t p)) (𝓝 (u,b)) (𝓝 (u,c)) := by
    have ha : Continuous (fun p : (Point n (ι → ℂ)) × ((ι → ℂ)) => (p.1,t p)) := by unfold t d;fun_prop
    simpa [d,t] using ha.continuousAt (x:=(u,b)) |>.tendsto
  have hu : Tendsto (fun p : (Point n (ι → ℂ)) × ((ι → ℂ)) => (shift v p.1 (t p),p.2)) (𝓝 (u,b)) (𝓝 (shift v u c,b)) :=
    ((shift_analytic v (u,c)).continuousAt.tendsto.comp ht').prodMk_nhds continuousAt_snd
  refine ⟨hb,?_,?_⟩
  · change Tendsto _ _ (𝓝 (s (shift v u (g u))))
    rw [hc];exact hs.continuous.tendsto.comp hx
  filter_upwards [continuousAt_fst.tendsto.eventually hd,ht'.eventually hk,hu.eventually hs.graph] with p hf hj hp
  refine ⟨fun h => ?_,fun he => he.symm ▸ hf⟩
  have hm := hA (d p) (offset_sub h.1 h₀.1)
  have hm' : p.2-(shift v p.1 (t p)).2 ∈ P.offsets := by
    convert offset_add hs.here.1 hm using 1
    dsimp [shift,t,d]
    rw [add_smul];abel
  have he : p.2 = s (shift v p.1 (t p)) := hp.mp ⟨hm',h.2.1⟩
  have hz : (pivot L bg q D v s) (p.1,t p) = 0 := by
    change (D.centralBranch q).root (point L bg p.1 _) = 0
    rw [← he];exact h.2.2
  have he' : t p = g p.1 := hj.mp hz
  rwa [he'] at he
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileSection
section -- module Hilbert16.Flags.ProfileLift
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
open Implicit
theorem Section.lift (hs : P.Section L bg q u u.2 s)
    (hK : ContDiffAt ℝ 1 (pivot L bg q D v s) (u,0)) (he : (pivot L bg q D v s) (u,0) = 0) (hu : IsUnit (ds (pivot L bg q D v s) (u,0))) :
    (P.step v D).Section L bg q u u.2 ((P.step v D).restore L bg q) ∧
      ∃ g : (Point n (ι → ℂ)) → ℂ,g u = 0 ∧ ContinuousAt g u ∧ (∀ᶠ x in 𝓝 u,(pivot L bg q D v s) (x,g x) = 0) ∧
        (P.step v D).restore L bg q =ᶠ[𝓝 u] fun x => s (shift v x (g x)) := by
  obtain ⟨e,he'⟩ := hu
  have hi : ((fderiv ℝ (pivot L bg q D v s) (u,0)).comp (ContinuousLinearMap.inr ℝ (Point n (ι → ℂ)) ℂ)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofUnit e,he'⟩
  let g := hK.implicitFunction one_ne_zero hi
  have hg : g u = 0 := hK.implicitFunction_apply_self one_ne_zero hi
  have hc := (hK.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  have hk : ∀ᶠ p in 𝓝 (u,(0:ℂ)),(pivot L bg q D v s) p = 0 ↔ p.2 = g p.1 := by
    filter_upwards [hK.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with p hp
    rw [he] at hp
    exact hp.trans eq_comm
  have ht : shift v u 0 = u := by simp [shift]
  have hs' : P.Section L bg q (shift v u 0) u.2 s := by rwa [ht]
  have hr := hs'.extend hg hc hk
  exact ⟨hr.congr hr.canonical,g,hg,hc,
    (hK.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ h => h.trans he,hr.canonical⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileLift
section -- module Hilbert16.Flags.ProfileCapture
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
variable {r R : ℝ}
public structure Capture (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (q : ℕ) (u : (Point n (ι → ℂ))) (r : ℝ) : Prop where
  continuous : ContinuousAt (P.restore L bg q) u
  near : ∀ᶠ x in 𝓝 u,P.Root L bg q x (P.restore L bg q x)
  unique : ∀ᶠ x in 𝓝 u,∀ a,‖a-x.2‖ ≤ r → P.Root L bg q x a → a = P.restore L bg q x
theorem Capture.here (h : P.Capture L bg q u r) : P.Root L bg q u ((P.restore L bg q) u) := h.near.self_of_nhds
theorem capture_of_bound (hs : ContinuousAt s u) (hd : ‖s u-u.2‖ < r)
    (hr : ∀ᶠ x in 𝓝 u,P.Root L bg q x (s x))
    (he : ∀ᶠ x in 𝓝 u,∀ a,‖a-x.2‖ ≤ r → P.Root L bg q x a → a = s x) :
    (P.restore L bg q) =ᶠ[𝓝 u] s ∧ P.Capture L bg q u r := by
  have hh : (P.restore L bg q) =ᶠ[𝓝 u] s := by
    filter_upwards [hr,he,(hs.sub continuousAt_snd).norm.tendsto.eventually_le_const hd] with x hx h₁ h₂
    exact hx.restore_eq fun a ha => h₁ a (ha.trans h₂)
  exact ⟨hh,hs.congr_of_eventuallyEq hh,(hh.and hr).mono fun x h => by rw [h.1];exact h.2,
    (hh.and he).mono fun x h => by rw [h.1];exact h.2⟩
theorem Capture.empty : (Profile.empty : Profile n ι).Capture L bg q u r := by
  have hu := Section.empty (L:=L) (bg:=bg) (q:=q) (u:=u)
  have ht := hu.congr hu.canonical
  refine ⟨ht.continuous,ht.near,?_⟩
  filter_upwards [hu.canonical] with x he a _ ha
  exact (sub_eq_zero.mp ha.1).trans he.symm
theorem Capture.graph (h : P.Capture L bg q u r) (hd : ‖(P.restore L bg q) u-u.2‖ < r) :
    P.Section L bg q u ((P.restore L bg q) u) (P.restore L bg q) := by
  refine ⟨rfl,h.continuous,?_⟩
  have hc : Continuous (fun p : (Point n (ι → ℂ)) × ((ι → ℂ)) => ‖p.2-p.1.2‖) := by fun_prop
  filter_upwards [continuousAt_fst.tendsto.eventually (h.unique.and h.near),
    hc.continuousAt.tendsto.eventually_le_const hd] with a ha he
  exact ⟨ha.1 _ he,fun ht => ht.symm ▸ ha.2⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileCapture
section -- module Hilbert16.Flags.ProfileFlex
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
variable {w : Point n (ι→ℂ)} {a d : β → Point n (ι→ℂ)} {r : ℝ}
theorem Capture.flex (h : P.Capture L bg q u r) (hs : P.Section L bg q w ((P.restore L bg q) u) s)
    (ha : Tendsto a m (𝓝 u)) (hd : Tendsto d m (𝓝 w))
    (he : ∀ᶠ x in m,(a x).1 = (d x).1 ∧ (d x).2-(a x).2 ∈ P.offsets) :
    (P.restore L bg q) ∘ a =ᶠ[m] s ∘ d := by
  refine hs.identical d hd _ (h.continuous.tendsto.comp ha) ?_
  filter_upwards [he,ha.eventually h.near] with x hx hz
  have ht := hz.change hx.2
  rwa [hx.1,Prod.mk.eta] at ht
theorem Section.capture (h : P.Section L bg q u u.2 (P.restore L bg q)) : P.Capture L bg q u 0 := by
  refine ⟨h.continuous,h.near,?_⟩
  have ht : Continuous (fun x : (Point n (ι → ℂ)) => (x,x.2)) := by fun_prop
  filter_upwards [ht.continuousAt.eventually h.graph] with x hx b hb hz
  have he : b = x.2 := sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  subst b;exact hx.mp hz
public def centerShift (u : (Point n (ι → ℂ))) (b : ((ι → ℂ))) (x : (Point n (ι → ℂ))) : (Point n (ι → ℂ)) := (x.1,x.2+(b-u.2))
theorem centerShift_analytic (x : (Point n (ι → ℂ))) : AnalyticAt ℂ (centerShift u b) x :=
  analyticAt_fst.prod (analyticAt_snd.add analyticAt_const)
omit [Fintype ι] in
theorem centerShift_here : centerShift u b u = (u.1,b) := by simp [centerShift]
theorem Capture.center (h : P.Capture L bg q u r) (hs : P.Section L bg q (u.1,(P.restore L bg q) u) ((P.restore L bg q) u) s) :
    (P.restore L bg q) =ᶠ[𝓝 u] s ∘ centerShift u ((P.restore L bg q) u) := by
  have ht : Tendsto (centerShift u ((P.restore L bg q) u)) (𝓝 u) (𝓝 (u.1,(P.restore L bg q) u)) := by
    rw [← centerShift_here];exact (centerShift_analytic _).continuousAt
  refine h.flex hs tendsto_id ht (.of_forall fun x => ⟨rfl,?_⟩)
  simpa only [centerShift,id_eq,add_sub_cancel_left] using h.here.1
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileFlex
section -- module Hilbert16.Flags.ProfileAnchor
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
variable {w : Point n (ι→ℂ)} {r : ℝ}
omit [Fintype ι] in
theorem point_eq (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (b : ((ι → ℂ))) :
    point L bg u b = point L bg w b := by
  have h := L.lower_rebuild (bg:=bg) (u:=(u.1,b)) (v:=(w.1,b)) (i:=Fin.last n) (fun j _ => he j) rfl
  refine Prod.ext (funext fun j => ?_) rfl
  have ht := congrArg (fun x => x.1 j) h
  simpa only [lowerPoint,if_pos (Fin.le_last j),point] using ht
omit [Fintype ι] in
theorem Root.relocate (h : P.Root L bg q u b) (he : ∀ j,¬L.dep j → u.1 j = w.1 j)
    (hw : w.2-u.2 ∈ P.offsets) : P.Root L bg q w b :=
  ⟨(h.change hw).1,(point_eq he b) ▸ h.2⟩
theorem Capture.relocate (h : P.Capture L bg q u r) (hs : P.Section L bg q w ((P.restore L bg q) u) s)
    {a d : β → Point n (ι→ℂ)} (ha : Tendsto a m (𝓝 u)) (hd : Tendsto d m (𝓝 w))
    (he : ∀ᶠ x in m,(∀ j,¬L.dep j → (a x).1 j = (d x).1 j) ∧ (d x).2-(a x).2 ∈ P.offsets) :
    (P.restore L bg q) ∘ a =ᶠ[m] s ∘ d := by
  refine hs.identical d hd _ (h.continuous.tendsto.comp ha) ?_
  filter_upwards [he,ha.eventually h.near] with x hx hz
  exact hz.relocate hx.1 hx.2
theorem Capture.translate (h : P.Capture L bg q u r) (hs : P.Section L bg q w ((P.restore L bg q) u) s)
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (hw : w.2 = (P.restore L bg q) u) :
    (P.restore L bg q) =ᶠ[𝓝 u] fun x => s (x+(w-u)) := by
  have ht : Tendsto (fun x => x+(w-u)) (𝓝 u) (𝓝 w) := by
    simpa using (tendsto_id (x:=𝓝 u)).add_const (w-u)
  refine h.relocate hs tendsto_id ht (.of_forall fun x => ⟨?_,?_⟩)
  · intro j hj;simp only [Prod.fst_add,Prod.fst_sub,Pi.add_apply,Pi.sub_apply,he j hj,sub_self,add_zero]
  simpa only [id_eq,Prod.snd_add,Prod.snd_sub,add_sub_cancel_left,hw] using h.here.1
public def arc (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (v : ((ι → ℂ))) (x : (Point n (ι → ℂ))) (t : ℂ) :=
  point L bg x (P.restore L bg (i.val+1) (shift v (lowerPoint i x) t))
theorem arc_free (u : (Point n (ι → ℂ))) (t : ℂ) (j : Fin (n+1)) (hj : ¬L.dep j) :
    (shift v (lowerPoint i u) t).1 j = (lowerPoint i (P.arc L bg i v u t)).1 j := by
  change (if j ≤ i then u.1 j else 0) = (if j ≤ i then L.regenerated bg j _ else 0)
  rw [L.regenerated_free bg hj]
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileAnchor
section -- module Hilbert16.Flags.Variations.Surplus
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {κ E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {l : Filter κ} {U V : κ → ℝ} {u : κ → E} {M : Masks l}
public def CostsAtMost (l : Filter κ) (V U : κ → ℝ) :=
  ∃ C > 0,∀ᶠ x in l,V x ≤ C*U x
public def CostsLess (l : Filter κ) (V U : κ → ℝ) :=
  ∀ C > 0,∀ᶠ x in l,V x ≤ C*U x
public def Masks.Surplus (M : Masks l) (U : κ → ℝ) :=
  ∀ C : ℝ,∀ᶠ x in l,∀ d ∈ M.weights x,C*U x ≤ d
lemma CostsLess.bound (h : CostsLess l V U) : CostsAtMost l V U := ⟨1,one_pos,h 1 one_pos⟩
lemma CostsAtMost.growth (h : CostsAtMost l V U) (hv : Tendsto V l atTop)
    (hu : ExpBound l V u) : ExpBound l U u := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,_,hb⟩ := h
  refine ⟨|a| * b,?_⟩
  filter_upwards [ha,hb,hv.eventually_ge_atTop 0] with x ha hb hv
  rw [mul_assoc]
  exact ha.trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) hv).trans
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))))
lemma growth_rate (hv : Tendsto U l atTop) (h : ExpBound l U u) : ∃ b ≤ 0,Rate l U b u := by
  obtain ⟨b,hb⟩ := h
  refine ⟨-|b|,neg_nonpos.mpr (abs_nonneg _),fun r hr => ?_⟩
  filter_upwards [hb,hv.eventually_ge_atTop 0] with x hx hv
  exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) hv))
lemma CostsLess.slow (h : CostsLess l V U) (hv : Tendsto V l atTop)
    (hu : ExpBound l V u) : Rate l U 0 u := by
  obtain ⟨a,ha⟩ := hu
  intro r hr
  have hb : 0 < |a|+1 := by positivity
  filter_upwards [ha,h _ (div_pos (neg_pos.mpr hr) hb),hv.eventually_ge_atTop 0] with x ha hh hv
  refine ha.trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ hb] at hh
  linarith [mul_le_mul_of_nonneg_right (le_abs_self a) hv]
lemma Masks.Surplus.flat (h : M.Surplus U) {r : ℝ} (hr : 0 < r)
    (hu : ∀ᶠ x in l,M.Damped x r ‖u x‖) (b : ℝ) : Rate l U b u := by
  intro a _
  filter_upwards [hu,h (a/r)] with x hx hw
  rcases hx with hx|⟨d,hd,hx⟩
  · rw [hx];exact Real.exp_nonneg _
  have hv := hw d hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hv
  exact hx.trans (Real.exp_le_exp.mpr (by linarith))
variable [NormedSpace ℝ E] [NormedSpace ℝ F] {g q : κ → E → F} {n : ℕ}
lemma Masks.Surplus.loss (h : M.Surplus U) (hp : M.Pair n u g q) (a : ℝ) :
    Orders l U a n u (g-q) := by
  obtain ⟨hg,hq,r,hr,he⟩ := M.pair_iff.mp hp
  refine Orders.of_total ((hg.regular.and hq).mono fun _ hh => hh.1.sub hh.2) (h.flat hr ?_ a)
  filter_upwards [he] with x he
  rwa [Real.norm_of_nonneg (maskSize_nonneg ..)]
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Surplus
section -- module Hilbert16.Flags.Variations.Own
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response.Masks
variable {κ : Type} {l : Filter κ} (M : Masks l)
public def phase (x : κ) : ℂ := M.V x
lemma phase_large : Tendsto (Complex.re ∘ M.phase) l atTop := M.large
lemma surplus : M.Surplus (Complex.re ∘ M.phase) := M.cheap
lemma affordable : CostsAtMost l M.V (Complex.re ∘ M.phase) :=
  ⟨1,one_pos,.of_forall fun _ => by rw [one_mul];exact le_rfl⟩
end Hilbert16.Flags.Response.Masks
end
end -- module Hilbert16.Flags.Variations.Own
section -- module Hilbert16.Flags.GradePrice
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
namespace Grade
variable {T : Type} [CommRing T] {G : Grade T} {v w : T}
theorem Priced.add (h : G.Priced v) (k : G.Priced w) : G.Priced (v+w) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨min a b,G.add (G.weaken ha (min_le_left ..)) (G.weaken hb (min_le_right ..))⟩
theorem Priced.neg (h : G.Priced v) : G.Priced (-v) := ⟨_,G.neg h.choose_spec⟩
theorem Priced.mul (h : G.Priced v) (k : G.Priced w) : G.Priced (v*w) :=
  ⟨_,G.mul h.choose_spec k.choose_spec⟩
theorem Priced.sum {J : Type} (s : Finset J) (u : J → T) (h : ∀ j ∈ s,G.Priced (u j)) :
    G.Priced (∑ j ∈ s,u j) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,G.zero _⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Priced.restrict {J : Type} [Fintype J] {v w d : J → T} {k : T}
    (hv : ∀ j,G.Priced (v j)) (hw : ∀ j,G.Priced (w j))
    (hd : ∀ j,G.Priced (d j)) (hk : G.Priced k) (j : J) : G.Priced (restrictSlope v w d k j) := by
  have h : G.Priced (dot v d) := Priced.sum _ _ fun j _ => (hv j).mul (hd j)
  rw [restrictSlope,sub_eq_add_neg]
  exact (hv j).add (((h.mul hk).mul (hw j)).neg)
end Grade
theorem ExpBound.priced {β : Type} {m : Filter β} {Z F : β → ℂ}
    (h : ExpBound m (Complex.re ∘ Z) F) (hz : Tendsto (Complex.re ∘ Z) m atTop) :
    (valueGrade hz).Priced F := by
  obtain ⟨a,_,ha⟩ := Response.growth_rate hz h
  exact ⟨a,ha⟩
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.GradePrice
section -- module Hilbert16.Implicit.Wirtinger
noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit
variable {ι : Type}
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x : ι → P} {k : ℕ}
  {s : P → E} {K : P × E → E} {p : P}
public def comm (I : P →L[ℝ] P) (J : E →L[ℝ] E) (d : P →L[ℝ] E) := d.comp I - J.comp d
/-- The one-dimensional operator is −2i ∂/∂z̄. -/
theorem comm_one (f : ℂ → ℂ) (z : ℂ) :
    let I := ContinuousLinearMap.mul ℝ ℂ Complex.I
    comm I I (fderiv ℝ f z) 1 = -2 * Complex.I * CauchyGreen.dbar f z := by
  change fderiv ℝ f z (Complex.I*1) - Complex.I * fderiv ℝ f z 1 = _
  rw [mul_one,CauchyGreen.dbar]
  linear_combination (fderiv ℝ f z Complex.I) * Complex.I_mul_I
theorem RegularAt.wirtinger (H : RegularAt K s p) (I : P →L[ℝ] P) (J : E →L[ℝ] E) :
    comm I J (fderiv ℝ s p) = -(Ring.inverse (ds K (p,s p))).comp
      (comm I J (dp K (p,s p)) + (comm J J (ds K (p,s p))).comp (fderiv ℝ s p)) := by
  let B := dp K (p,s p)
  let A := ds K (p,s p)
  let D := fderiv ℝ s p
  have h (v : P) : A (D v) = -B v := eq_neg_of_add_eq_zero_right (H.equation v)
  have hinv (w : E) : Ring.inverse A (A w) = w :=
    congrArg (fun C : E →L[ℝ] E => C w) (Ring.inverse_mul_cancel _ H.invertible)
  ext v
  change D (I v) - J (D v) =
    -Ring.inverse A (B (I v) - J (B v) + (A (J (D v)) - J (A (D v))))
  rw [← hinv (D (I v) - J (D v)),← map_neg (Ring.inverse A),map_sub A,h,h,map_neg J]
  congr 1
  abel
/-- Estimates of the independent Jacobian and both of its Wirtinger
defects generate the defect estimates for every requested jet of the
root. The hypotheses are evaluated only on the selected graph. -/
theorem defect_jets [CompleteSpace E] (hU : Tendsto U l atTop)
    (hs : RegularAlong l U x K s) (h₀ : Rate l U 0 (s ∘ x))
    (I : P →L[ℝ] P) (J : E →L[ℝ] E)
    (hK : Jets l U a (graph s ∘ x) (graph s ∘ x) k (fderiv ℝ K) (fderiv ℝ K))
    (hP : Jets l U a (graph s ∘ x) (graph s ∘ x) k (comm I J ∘ dp K) (fun _ => 0))
    (hE : Jets l U a (graph s ∘ x) (graph s ∘ x) k (comm J J ∘ ds K) (fun _ => 0)) :
    Jets l U a x x k (comm I J ∘ fderiv ℝ s) (fun _ => 0) := by
  have h := Jets.implicit hU hs hs (Compared.same h₀) hK
  have hd := (hK.graph h.lower hU).clmComp (Jets.const hU (ContinuousLinearMap.inr ℝ P E)) hU
  have hi := hd.inverse hU hs.unit hs.unit hs.loss hs.loss
  have hp := hP.graph h.lower hU
  have he := (hE.graph h.lower hU).clmComp h.2.2.2 hU
  have hh := (hi.clmComp (hp.add he hU) hU).neg hU
  refine hh.congr ?_ ?_
  · exact hs.regular.mono fun _ hi => hi.mono fun p hp => (hp.wirtinger I J).symm
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun p => by simp
end Hilbert16.Implicit
end
end -- module Hilbert16.Implicit.Wirtinger
section -- module Hilbert16.Flags.JetRoot
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit
variable {α X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {s : α → X → E} {K : α → X × E → E} {N : ℕ}
public structure JetRoot (l : Filter α) (V : α → ℝ) (N : ℕ) (K : α → X × E → E)
    (s : α → X → E) (x : α → X) : Prop where
  late : Tendsto V l atTop
  equation : ∀ᶠ a in l,∀ᶠ z in 𝓝 (x a),K a (z,s a z) = 0
  smooth : ∀ᶠ a in l,ContDiffAt ℝ (N+1:ℕ) (s a) (x a)
  field : ExpJets l V (N+1) K (fun a => (x a,s a (x a)))
  value : ExpBound l V (fun a => s a (x a))
  slope : ∃ d : (E →L[ℝ] E)ˣ,Tendsto (fun a => ds (K a) (x a,s a (x a))) l (𝓝 (d:E →L[ℝ] E))
namespace JetRoot
variable (h : JetRoot l V N K s x)
include h
lemma near : ∀ᶠ a in l,∀ᶠ z in 𝓝 (x a),RegularAt (K a) (s a) z := by
  obtain ⟨d,hd⟩ := h.slope
  have he := hd.eventually (Units.isOpen.eventually_mem d.isUnit)
  have hn : ((N+1:ℕ):WithTop ℕ∞) ≠ 0 := by simp
  filter_upwards [he,h.field.regular,h.smooth,h.equation] with a he hk hs hz
  have hh : ContinuousAt (Implicit.graph (s a)) (x a) := continuousAt_id.prodMk hs.continuousAt
  have hd : ContinuousAt (ds (K a)) (((fun a => (x a,s a (x a)))) a) := (hk.continuousAt_fderiv hn).clm_comp continuousAt_const
  filter_upwards [hs.eventually (by simp),hh.eventually (hk.eventually (by simp)),
    hh.eventually (hd.eventually (Units.isOpen.eventually_mem he)),eventually_eventually_nhds.mpr hz] with z hs hk hd hz
  exact ⟨hz,hs.differentiableAt hn,hk.differentiableAt hn,hd⟩
omit [CompleteSpace E] in
lemma dp_bound : ExpJets l V N (fun a => dp (K a)) (fun a => (x a,s a (x a))) := by
  let D := (ContinuousLinearMap.compL ℝ X (X × E) E).flip (ContinuousLinearMap.inl ℝ X E)
  exact (h.field.diff h.late).linear h.late D
omit [CompleteSpace E] in
lemma ds_bound : ExpJets l V N (fun a => ds (K a)) (fun a => (x a,s a (x a))) := by
  let D := (ContinuousLinearMap.compL ℝ E (X × E) E).flip (ContinuousLinearMap.inr ℝ X E)
  exact (h.field.diff h.late).linear h.late D
lemma inverse_bound : ExpJets l V N (fun a => Ring.inverse ∘ ds (K a)) (fun a => (x a,s a (x a))) := by
  obtain ⟨d,hd⟩ := h.slope
  have hi := (analyticAt_inverse (𝕜:=ℝ) d).contDiffAt (n:=N)
  exact (ExpJets.at_limit h.late hd hi).comp (f:=fun a => ds (K a)) h.ds_bound h.late
lemma velocity_bound : ExpJets l V N (fun a z => -(Ring.inverse (ds (K a) z)).comp (dp (K a) z)) (fun a => (x a,s a (x a))) := by
  have hu := h.inverse_bound.bilin h.dp_bound h.late (ContinuousLinearMap.compL ℝ X E E)
  exact hu.linear h.late (-ContinuousLinearMap.id ℝ (X →L[ℝ] E))
theorem bound : ExpJets l V (N+1) s x := by
  have hr (k : ℕ) (hk : k ≤ N+1) : ∀ᶠ a in l,ContDiffAt ℝ k (s a) (x a) :=
    h.smooth.mono fun _ h => h.of_le (by exact_mod_cast hk)
  have hu : ∀ k : ℕ,k ≤ N+1 → ExpJets l V k s x := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨hr 0 hk,fun t ht => ?_⟩
      obtain rfl : t=0 := by omega
      exact h.value.of_le (.of_forall fun _ => (norm_iteratedFDeriv_zero ..).le)
    | succ k ih =>
      intro hk
      have hi := (h.velocity_bound.lower (show k ≤ N by omega)).graph (ih (by omega)) h.late
      have hd : ExpJets l V k (fun a => fderiv ℝ (s a)) x :=
        hi.congr (h.near.mono fun _ h => h.mono fun _ h => h.derivative.fderiv.symm)
      exact ExpJets.next h.value hd (hr _ hk)
  exact hu _ le_rfl
end JetRoot
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.JetRoot
section -- module Hilbert16.Flags.PivotWindow
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.DiscEstimate
public structure Window (c : ℂ) where
  domain : Set ℂ
  near : domain ∈ 𝓝 c
  bound : ℝ
  unit : c ≠ 0
  control : ∀ᶠ T : ℂ →L[ℝ] ℂ in 𝓝 0,∀ a ∈ domain,
    let F := gradient a + T
    ‖ContinuousLinearMap.id ℝ ℂ - (gradient c⁻¹).comp F‖ ≤ 1/2 ∧ IsUnit F ∧ ‖Ring.inverse F‖ ≤ bound
variable {c : ℂ}
theorem gradient_unit (hc : c ≠ 0) : IsUnit (gradient c) := by
  refine ⟨⟨_,gradient c⁻¹,?_,?_⟩,rfl⟩
  · ext t;change c*(c⁻¹*t) = t;rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  ext t;change c⁻¹*(c*t) = t;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
theorem window (hc : c ≠ 0) : Nonempty (Window c) := by
  obtain ⟨d,hd⟩ := gradient_unit hc
  have hi := (analyticAt_inverse (𝕜:=ℝ) d).continuousAt.norm.tendsto
  rw [hd] at hi
  let H := fun F : ℂ →L[ℝ] ℂ => ‖ContinuousLinearMap.id ℝ ℂ - (gradient c⁻¹).comp F‖
  have ha : Continuous H := by unfold H;fun_prop
  have hb : H (gradient c) < 1/2 := by
    have h : (gradient c⁻¹).comp (gradient c) = ContinuousLinearMap.id ℝ ℂ := by
      ext t;change c⁻¹*(c*t) = t;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    simp [H,h]
  have hs := (ha.continuousAt.tendsto.eventually_le_const hb).and
    ((Units.isOpen.eventually_mem (gradient_unit hc)).and (hi.eventually_le_const (lt_add_one _)))
  let A := fun p : ℂ × (ℂ →L[ℝ] ℂ) => gradient p.1+p.2
  have hg : Continuous A := by unfold A gradient;fun_prop
  have ht : Tendsto A (𝓝 (c,0)) (𝓝 (gradient c)) := by simpa [A] using hg.continuousAt (x:=(c,0)) |>.tendsto
  obtain ⟨S,hS,T,hT,h⟩ := mem_nhds_prod_iff.mp (ht.eventually hs)
  exact ⟨⟨S,hS,_,hc,Filter.mem_of_superset hT fun x hx a ha => h (a:=(a,x)) ⟨ha,hx⟩⟩⟩
theorem Window.apply {β : Type} {m : Filter β} (W : Window c) {F : β → ℂ →L[ℝ] ℂ} {a : β → ℂ}
    (ha : ∀ᶠ t in m,a t ∈ W.domain) (he : Tendsto (fun t => F t-gradient (a t)) m (𝓝 0)) :
    ∀ᶠ t in m,‖ContinuousLinearMap.id ℝ ℂ - (gradient c⁻¹).comp (F t)‖ ≤ 1/2 ∧
      IsUnit (F t) ∧ ‖Ring.inverse (F t)‖ ≤ W.bound := by
  filter_upwards [ha,he.eventually W.control] with t ha he
  simpa only [add_sub_cancel] using he _ ha
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.PivotWindow
section -- module Hilbert16.Flags.MaskLive
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}
open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}
open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]
namespace Masks
variable {M : Masks l}
public def Live (M : Masks l) (x : ι → X) (f : ι → X → Y) := ∃ q,M.Formula x f q
namespace Live
variable {x' : ι → X}
theorem shift (h : M.Live x f) (he : x =ᶠ[l] x') : M.Live x' f :=
  ⟨_,h.choose_spec.shift he⟩
theorem exp (h : M.Live x f) (k : ℕ) : ExpJets l M.V k f x := (h.choose_spec.pair k).exp
theorem bound (h : M.Live x f) : ExpBound l M.V (read f x) :=
  ((h.exp 0).size 0 le_rfl).of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_zero])
theorem comp (hg : M.Live (read f x) g) (hf : M.Live x f) : M.Live x (compose g f) :=
  ⟨_,hg.choose_spec.comp hf.choose_spec⟩
theorem prod {b : ι → X → E} (h : M.Live x f) (ht : M.Live x b) :
    M.Live x (fun i y => (f i y,b i y)) := ⟨_,h.choose_spec.prod ht.choose_spec⟩
theorem congr {b : ι → X → Y} (h : M.Live x f) (hb : Agrees l x f b) : M.Live x b :=
  ⟨_,h.choose_spec.congr hb (.of_forall fun _ => .rfl)⟩
variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y]
theorem linear (T : X →L[ℂ] Y) (ht : ExpBound l M.V (T ∘ x)) : M.Live x (fun _ => T) :=
  ⟨_,.pure (fun _ => M.projection (T.restrictScalars ℝ) ht) (.of_forall fun _ => T.analyticAt _)⟩
theorem implicit [CompleteSpace X] [CompleteSpace Y] {K : ι → X × Y → Y}
    (hK : M.Live (read (Reexpansion.graph f) x) K)
    (hz : ∀ᶠ i in l,ContinuousAt (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),K i (z,f i z) = 0)
    (hu : ∀ᶠ i in l,IsUnit (ds (K i) (x i,f i (x i))))
    (he : ExpBound l M.V (fun i => Ring.inverse (ds (K i) (x i,f i (x i)))))
    (hv : ExpBound l M.V (read f x)) : M.Live x f :=
  ⟨_,hK.choose_spec.implicit hz hu he hv⟩
end Live
end Masks
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.MaskLive
section -- module Hilbert16.Flags.ProfileHealth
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
open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
public structure Healthy (P : Profile n ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (H : Site L i z t m) : Prop where
  localRoot : ∀ᶠ a in m,P.Section L bg (i.val+1) (lowerPoint i (z a)) (z a).2 (P.restore L bg (i.val+1))
  live : H.masks.Live (lowerPoint i ∘ z) (fun _ => P.restore L bg (i.val+1))
theorem bounded_input (h : Active H bg c) : ExpBound m ((H.masks)).V ((lowerPoint i ∘ z)) := by
  have he : ((H.masks)).Live ((lowerPoint i ∘ z)) (fun _ => reset L i bg) := ⟨_,h.reset⟩
  refine he.bound.of_le ?_
  filter_upwards [h.exacts] with a ha
  exact (congrArg norm (reset_here ha)).ge
theorem Healthy.empty (h : Active H bg c) : (Profile.empty : Profile n ι).Healthy bg H := by
  have hu (a : β) := Section.empty (L:=L) (bg:=bg) (q:=i.val+1) (u:=((lowerPoint i ∘ z)) a)
  refine ⟨.of_forall fun a => (hu a).congr (hu a).canonical,?_⟩
  let π := ContinuousLinearMap.snd ℂ (Fin (n+1) → ℂ) ((ι → ℂ))
  have ht := Masks.Live.linear (x:=((lowerPoint i ∘ z))) π ((bounded_input h).of_le (.of_forall fun a => norm_snd_le (((lowerPoint i ∘ z)) a)))
  exact ht.congr (.of_forall fun a => (hu a).canonical.symm)
theorem shift_live (h : Active H bg c) (v : ((ι → ℂ))) : ((H.masks)).Live ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) (fun _ => uncurry (shift v)) := by
  let A := ContinuousLinearMap.fst ℂ (Point n (ι → ℂ)) ℂ + (ContinuousLinearMap.snd ℂ (Point n (ι → ℂ)) ℂ).smulRight (0,v)
  have ha : (A : _ → _) = uncurry (shift v) := by
    funext p;change p.1+p.2 • (0,v) = _;ext <;> simp [uncurry,shift]
  rw [← ha]
  refine Masks.Live.linear A ((bounded_input h).of_le (.of_forall fun a => ?_))
  change ‖A (((lowerPoint i ∘ z)) a,0)‖ ≤ ‖((lowerPoint i ∘ z)) a‖
  rw [ha];simp [shift]
theorem Healthy.perturb (hp : P.Healthy bg H) (h : Active H bg c) (v : ((ι → ℂ))) :
    ((H.masks)).Live ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) (fun _ p => (P.restore L bg (i.val+1)) (shift v p.1 p.2)) := by
  have he : (lowerPoint i ∘ z) =ᶠ[m] Reexpansion.read (fun _ => uncurry (shift v)) ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) := by
    exact .of_forall fun a => by simp [Reexpansion.read,shift]
  exact (hp.live.shift he).comp (shift_live h v)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileHealth
section -- module Hilbert16.Flags.ProfileEquation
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
open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {F : Point n (ι→ℂ) → ℂ}
theorem Healthy.equation (hp : P.Healthy bg H) (h : Active H bg c)
    (hf : samples L i z t bg F S m) (v : ((ι → ℂ))) :
    ((H.masks)).Live ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) (fun _ p => F (point L bg p.1 ((P.restore L bg (i.val+1)) (shift v p.1 p.2)))) := by
  let E := (ContinuousLinearMap.fst ℂ (Fin (n+1) → ℂ) ((ι → ℂ))).comp (ContinuousLinearMap.fst ℂ (Point n (ι → ℂ)) ℂ)
  have he : ((H.masks)).Live ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) (fun _ => E) := Masks.Live.linear E
    ((bounded_input h).of_le (.of_forall fun a => norm_fst_le (((lowerPoint i ∘ z)) a)))
  let B' := fun p : (Point n (ι → ℂ)) × ℂ => (p.1.1,(P.restore L bg (i.val+1)) (shift v p.1 p.2))
  have hb : ((H.masks)).Live ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) (fun _ => B') := he.prod (hp.perturb h v)
  let A' := reset L i bg ∘ B'
  have hb' : (lowerPoint i ∘ z) =ᶠ[m] B' ∘ ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) := by
    filter_upwards [hp.localRoot] with a ha
    change lowerPoint i (z a) = ((lowerPoint i (z a)).1,(P.restore L bg (i.val+1)) (shift v (lowerPoint i (z a)) 0))
    rw [show shift v (lowerPoint i (z a)) 0 = lowerPoint i (z a) by simp [shift],ha.base]
    rfl
  have ha' : (lowerPoint i ∘ z) =ᶠ[m] A' ∘ ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) := by
    filter_upwards [h.exacts,hb'] with a hx he
    exact (reset_here hx).symm.trans (congrArg (reset L i bg) he)
  have hm : ((H.masks)).Live (B' ∘ ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ))))) (fun _ => reset L i bg) := ⟨_,h.reset.shift hb'⟩
  have ha : ((H.masks)).Live ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) (fun _ => A') := hm.comp (f:=fun _ => B') (x:=((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ))))) hb
  obtain ⟨hl,hr⟩ := H.equivalent.mp hf
  have hu : ((H.masks)).Live (A' ∘ ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ))))) (fun _ => S.live) := ⟨_,hl.shift ha'⟩
  refine (hu.comp (f:=fun _ => A') (x:=((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ))))) ha).congr ?_
  filter_upwards [ha',hr,(ha.exp 0).regular] with a he hr hc
  change lowerPoint i (z a) = A' (((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) a) at he
  rw [he] at hr
  filter_upwards [hc.continuousAt.eventually hr] with p he
  exact (he _ (L.rebuild_balanced _ _) rfl).symm
theorem Healthy.zero (hp : P.Healthy bg H) (h : Active H bg c)
    (hf : samples L i z t bg (D.centralBranch (i.val+1)).root S m)
    (hz : ∀ᶠ a in m,(D.centralBranch (i.val+1)).root (z a) = 0) :
    ∀ᶠ a in m,(pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) a) = 0 := by
  filter_upwards [hp.localRoot,h.exacts,(H.equivalent.mp hf).2,hz] with a ha hx hr hz
  have he := hr.self_of_nhds
  unfold pivot
  rw [show shift v ((((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) a).1) ((((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) a).2) = lowerPoint i (z a) by simp [shift],ha.base]
  exact (he _ (L.rebuild_balanced _ _) (reset_here hx)).trans ((he _ hx rfl).symm.trans hz)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileEquation
section -- module Hilbert16.Flags.ProfileAdvance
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
open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
theorem Healthy.advance (hp : P.Healthy bg H) (h : Active H bg c)
    (hf : samples L i z t bg (D.centralBranch (i.val+1)).root S m)
    (hz : ∀ᶠ a in m,(D.centralBranch (i.val+1)).root (z a) = 0)
    (hi : ∀ᶠ a in m,IsUnit (ds (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) a))) (he : ExpBound m ((H.masks)).V (Ring.inverse ∘ ds (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) ∘ ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))))) :
    (P.step v D).Healthy bg H := by
  let R := (P.step v D).restore L bg (i.val+1)
  have hk : ((H.masks)).Live ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) (fun _ => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1)))) := hp.equation h hf v
  let V := fun (a : β) (g : (Point n (ι → ℂ)) → ℂ) => g (((lowerPoint i ∘ z)) a) = 0 ∧ ContinuousAt g (((lowerPoint i ∘ z)) a) ∧
    (∀ᶠ x in 𝓝 (((lowerPoint i ∘ z)) a),(pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (x,g x) = 0) ∧ R =ᶠ[𝓝 (((lowerPoint i ∘ z)) a)] fun x => (P.restore L bg (i.val+1)) (shift v x (g x))
  have hh : ∀ᶠ a in m,(P.step v D).Section L bg (i.val+1) (((lowerPoint i ∘ z)) a) (z a).2 R ∧ ∃ g,V a g := by
    filter_upwards [hp.localRoot,(hk.exp 1).regular,hp.zero (v:=v) h hf hz,hi] with a ha hb hc hd
    exact ha.lift hb hc hd
  let g := fun a => Classical.epsilon (V a)
  have hg : ∀ᶠ a in m,V a (g a) := hh.mono fun _ h => Classical.epsilon_spec h.2
  have hu : ((fun a => (((lowerPoint i ∘ z)) a,(0:ℂ)))) =ᶠ[m] Reexpansion.read (Reexpansion.graph g) ((lowerPoint i ∘ z)) :=
    hg.mono fun _ h => Prod.ext rfl h.1.symm
  have hs : ((H.masks)).Live ((lowerPoint i ∘ z)) g := by
    refine (hk.shift hu).implicit (hg.mono fun _ h => ⟨h.2.1,h.2.2.1⟩) ?_ ?_ ?_
    · filter_upwards [hg,hi] with a ha hb;rw [ha.1];exact hb
    · refine he.of_le ?_
      filter_upwards [hg] with a ha;rw [ha.1];rfl
    exact (ExpBound.const H.large (0:ℂ)).of_le (hg.mono fun _ h => (congrArg norm h.1).le)
  have ha : ((H.masks)).Live ((lowerPoint i ∘ z)) (fun _ => id) := Masks.Live.linear (ContinuousLinearMap.id ℂ (Point n (ι → ℂ))) (bounded_input h)
  refine ⟨hh.mono fun _ h => h.1,?_⟩
  exact (((hp.perturb h v).shift hu).comp (ha.prod hs)).congr (hg.mono fun _ h => h.2.2.2.symm)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileAdvance
section -- module Hilbert16.Flags.ProfileGuard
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
open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
open DiscEstimate
public def Each (C : Profile n ι → ((ι → ℂ)) → Tree n ((ι → ℂ)) (n+1) → Prop) : Profile n ι → Prop
  | .empty => True
  | .step Q d E => Each C Q ∧ C Q d E
omit [Fintype ι] in
theorem Each.mono {C K : Profile n ι → ((ι → ℂ)) → Tree n ((ι → ℂ)) (n+1) → Prop}
    (h : P.Each C) (hg : ∀ Q d E,C Q d E → K Q d E) : P.Each K := by
  induction P with
  | empty => trivial
  | step P v D ih => exact ⟨ih h.1,hg _ _ _ h.2⟩
public def safe {a : ℂ} (W : Window a) : Set ℂ := W.domain ∩ {c | ‖a‖/2 < ‖c‖}
theorem safe_mem {a : ℂ} (W : Window a) : safe W ∈ 𝓝 a :=
  inter_mem W.near (continuous_norm.continuousAt.tendsto.eventually_const_lt (half_lt_self (norm_pos_iff.mpr W.unit)))
public def slope (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (v : ((ι → ℂ))) (D : Tree n ((ι → ℂ)) (n+1)) (i : Fin (n+1)) := (P.motion L bg v).partialRow L bg D (i.val+1)
public def Guarded (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (z : β → (Point n (ι → ℂ))) (t : β → ℂ) (m : Filter β) :=
  P.Each fun Q d E => (∃ S,samples L i z t bg (E.centralBranch (i.val+1)).root S m) ∧
    ∃ a,∃ W : Window a,∀ᶠ x in m,Q.slope L bg d E i (z x) ∈ safe W
theorem safe_bounded {a : ℂ} {W : Window a} {g : β → ℂ} (hg : ∀ᶠ x in m,g x ∈ safe W) :
    (∀ᶠ x in m,g x ≠ 0) ∧ ∀ᶠ x in m,‖(g x)⁻¹‖ ≤ (‖a‖/2)⁻¹ := by
  have ht := half_pos (norm_pos_iff.mpr W.unit)
  refine ⟨hg.mono fun _ h => norm_pos_iff.mp (ht.trans h.2),?_⟩
  filter_upwards [hg] with x hx
  rw [norm_inv];exact inv_anti₀ ht hx.2.le
theorem Guarded.agree (h : P.Guarded L bg i z t m) :
    ∀ᶠ r in m,∀ᶠ w in 𝓝 (lowerPoint i (z r)),∀ x x',L.Balanced bg x → L.Balanced bg x' →
      lowerPoint i x = w → lowerPoint i x' = w → (P.solves (i.val+1) x ↔ P.solves (i.val+1) x') := by
  induction P with
  | empty => exact .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => Iff.rfl
  | step P v D ih =>
    obtain ⟨S,hs⟩ := h.2.1
    obtain ⟨a,_,C,hc⟩ := hs 0
    filter_upwards [ih h.1,hc] with r hr hc
    filter_upwards [hr,hc.reads] with w hw hh x x' hb hb' he he'
    simp only [solves,hw x x' hb hb' he he',hh _ hb he,hh _ hb' he']
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileGuard
section -- module Hilbert16.Flags.ProfileProjection
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
open scoped Classical
open Spectrum Grade GraphTangent
namespace Profile
variable (L bg) (q : ℕ) (x : β → Point n (ι→ℂ))
    {z : β → ℂ} (hz : Tendsto (Complex.re ∘ z) m atTop)
    (e : ι → β → ℂ)
public def OnShell : Profile n ι → Prop
  | .empty => True
  | .step P v D =>
    let V := P.motion L bg v
    OnShell P ∧ (∀ᶠ r in m,V.partialRow L bg D (q+1) (x r) ≠ 0) ∧
    ((valueGrade hz)).Priced (V.partialRow L bg D (q+1) ∘ x)⁻¹ ∧
    (∀ j,((valueGrade hz)).Priced (V.velocities q x j)) ∧ (∀ j,((valueGrade hz)).Priced (readings L bg D q x j)) ∧
    dot e (readings L bg D q x) ∈ ((valueGrade hz)).flat
variable {L bg q x hz e} {P : Profile n ι}
    {I : Type} [Fintype I] (a : I → β → ℂ) (w : I → ι → ℂ)
theorem OnShell.project (h : P.OnShell L bg q x hz e)
    (hv : ∀ᶠ r in m,(fun j => e j r - ∑ i,a i r * w i j) ∈ P.offsets) :
    ∀ j,e j - ∑ i,a i*(P.motion L bg (w i)).velocities q x j ∈ ((valueGrade hz)).flat := by
  induction P generalizing I with
  | empty =>
    intro j t
    refine Implicit.Rate.zero ?_
    filter_upwards [hv] with r hr
    have ht := congrFun (show (fun j => e j r - ∑ i,a i r * w i j) = 0 from hr) j
    simpa only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,motion,velocities,comp_apply,Pi.zero_apply] using ht
  | step P v D ih =>
    let g := fun r j => e j r - ∑ i,a i r * w i j
    let b := fun r => if t : ∃ c : ℂ,g r-c • v ∈ P.offsets then t.choose else 0
    let u : I ⊕ Unit → β → ℂ := Sum.elim a (fun _ => b)
    let d : I ⊕ Unit → ι → ℂ := Sum.elim w (fun _ => v)
    have hd : ∀ᶠ r in m,(fun j => e j r - ∑ i,u i r*d i j) ∈ P.offsets := by
      filter_upwards [hv] with r hr
      change ∃ c : ℂ,g r - c • v ∈ P.offsets at hr
      have hg : g r - b r • v ∈ P.offsets := by
        simp only [b,dif_pos hr];exact hr.choose_spec
      convert hg using 1
      ext j
      simp [u,d,Fintype.sum_sum_type,g,sub_add_eq_sub_sub]
    obtain ⟨hP,hn,hk,hw,hr,he⟩ := h
    have hi := ih u d hP hd
    have h₁ (j) : e j-(∑ i,a i*(P.motion L bg (w i)).velocities q x j)-b*(P.motion L bg v).velocities q x j ∈ ((valueGrade hz)).flat := by
      simpa [u,d,Fintype.sum_sum_type,sub_add_eq_sub_sub] using hi j
    exact GraphTangent.project hz a b e hn hk hw hr he h₁
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileProjection
section -- module Hilbert16.Flags.ProfileCost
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
open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
open Spectrum Grade GraphTangent
variable {Z : β → ℂ} (hz : Tendsto (Complex.re ∘ Z) m atTop)
    (hc : CostsAtMost m H.masks.V (Complex.re ∘ Z))
theorem sample_bound (h : Active H bg c) {F : Point n (ι→ℂ) → ℂ}
    (hf : samples L i z t bg F S m) : ExpBound m ((H.masks)).V (F ∘ z) := by
  obtain ⟨hs,he⟩ := H.equivalent.mp hf
  have ha : ((H.masks)).Live ((lowerPoint i ∘ z)) (fun _ => S.live) := ⟨_,hs⟩
  refine ha.bound.of_le ?_
  filter_upwards [he,h.exacts] with a he ha
  exact (congrArg norm (he.self_of_nhds _ ha rfl)).le
include hc in
theorem prices_readings (h : Active H bg c)
    (hf : samples L i z t bg (D.centralBranch (i.val+1)).root S m) (j : ι) :
    ((valueGrade hz)).Priced (readings L bg D i.val z j) :=
  (hc.growth H.large (sample_bound h (h.sense (0,Pi.single j 1) hf))).priced hz
include hc in
theorem Guarded.prices (hp : P.Guarded L bg i z t m) (h : Active H bg c) :
    ∀ w j,((valueGrade hz)).Priced ((P.motion L bg w).velocities i.val z j) := by
  induction P with
  | empty => exact fun w j => ⟨0,Rate.const hz (w j)⟩
  | step P v D ih =>
    obtain ⟨hg,⟨S,hs⟩,a,W,hW⟩ := hp
    have hu : ((valueGrade hz)).Priced ((P.motion L bg v).partialRow L bg D (i.val+1) ∘ z)⁻¹ :=
      (ExpBound.bounded hz (safe_bounded hW).2).priced hz
    intro w j
    rw [motion,constrain_velocities]
    exact Priced.restrict (ih hg w) (ih hg v) (prices_readings hz hc h hs) hu j
include hc in
theorem Guarded.shell {e : ι → β → ℂ} (hp : P.Guarded L bg i z t m) (h : Active H bg c)
    (he : P.Each fun _ _ D => dot e (readings L bg D i.val z) ∈ ((valueGrade hz)).flat) :
    P.OnShell L bg i.val z hz e := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    obtain ⟨hg,⟨S,hs⟩,a,W,hW⟩ := hp
    obtain ⟨hn,hu⟩ := safe_bounded hW
    exact ⟨ih hg he.1,hn,(ExpBound.bounded hz hu).priced hz,
      Guarded.prices hz hc hg h v,prices_readings hz hc h hs,he.2⟩
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileCost
section -- module Hilbert16.Flags.Variations.Column
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × ℝ)} {U : κ × ℝ → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → ℝ → Point n (ι → ℂ)}
    {place : κ × ℝ → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
public def columns (A : (Point n (ι → ℂ)) →L[ℝ] ℂ) (v : ((ι → ℂ))) := ∑ k,v k*A (0,Pi.single k 1)
lemma columns_complex (B : (Point n (ι → ℂ)) →L[ℂ] ℂ) (v : ((ι → ℂ))) :
    columns (B.restrictScalars ℝ) v = B (0,v) := by
  have he := CauchyGreen.eval_complex (B.comp (.inr ℂ _ _)) v
  change B (0,v) = ∑ k,B (0,Pi.single k 1)*v k at he
  rw [he];exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma columns_bound (A : (Point n (ι → ℂ)) →L[ℝ] ℂ) (v : ((ι → ℂ))) :
    ‖columns A v‖ ≤ (Fintype.card ι:ℝ)*‖A‖*‖v‖ := by
  have h (k : ι) : ‖A (0,Pi.single k 1)‖ ≤ ‖A‖ := by
    simpa [Prod.norm_def,Pi.norm_single] using A.le_opNorm (0,Pi.single k 1)
  calc
    _ ≤ ∑ k,‖v k*A (0,Pi.single k 1)‖ := norm_sum_le ..
    _ ≤ ∑ _k : ι,‖v‖*‖A‖ := Finset.sum_le_sum fun k _ =>
      (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm v k) (h k) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
lemma columns_gap (A : (Point n (ι → ℂ)) →L[ℝ] ℂ) (B : (Point n (ι → ℂ)) →L[ℂ] ℂ) (v : ((ι → ℂ))) :
    ‖A (0,v) - columns A v‖ ≤ (1 + Fintype.card ι)*‖A - B.restrictScalars ℝ‖*‖v‖ := by
  let C := A-B.restrictScalars ℝ
  have h : columns C v = columns A v - columns (B.restrictScalars ℝ) v := by
    simp only [columns,C,sub_apply,mul_sub,Finset.sum_sub_distrib]
  have he : A (0,v) - columns A v = C (0,v) - columns C v := by
    rw [h,columns_complex]
    change _ = (A (0,v)-B (0,v)) - (columns A v - B (0,v))
    abel
  have hd : ‖C (0,v)‖ ≤ ‖C‖*‖v‖ := by simpa [Prod.norm_def] using C.le_opNorm (0,v)
  rw [he]
  exact ((norm_sub_le ..).trans (add_le_add hd (columns_bound C v))).trans_eq (by unfold C; ring)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Column
section -- module Hilbert16.Flags.Variations.Sliding
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    [IsScalarTower ℝ ℂ Y] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → Y → ℂ} {γ : κ → E → Point n Y}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : Y}
    {F : Point n Y → ℂ} {S : RowFormula n Y}
public structure Sliding (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (l : Filter (κ × E)) (γ : κ → E → Point n Y) : Prop where
  valid : ∀ᶠ x in l,∀ᶠ t in 𝓝 x.2,L.Balanced bg (γ x.1 t) ∧
    ∀ j ≤ i,¬L.dep j → (γ x.1 t).1 j = (γ x.1 x.2).1 j
  smooth : ∀ᶠ x in l,DifferentiableAt ℝ (Prod.snd ∘ γ x.1) x.2
public def velocity (γ : κ → E → Point n Y) (d : E) (x : κ × E) := fderiv ℝ (Prod.snd ∘ γ x.1) x.2 d
public def liveMap (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (S : RowFormula n Y) (p : Point n Y) := fderiv ℝ (S.live ∘ reset L i bg) (lowerPoint i p)
public def frozenMap (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (S : RowFormula n Y) (p : Point n Y) := fderiv ℂ (S.frozen p ∘ reset L i bg) (lowerPoint i p)
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Active.curve_formula (h : Active H bg y) (hs : samples L i (uncurry γ) place bg F S l) :
    H.masks.Formula ((lowerPoint i ∘ uncurry γ)) (fun _ => S.live ∘ (Hilbert16.Flags.Response.reset L i bg)) (fun x => S.frozen (uncurry γ x) ∘ (Hilbert16.Flags.Response.reset L i bg)) := by
  have hb : ((lowerPoint i ∘ uncurry γ)) =ᶠ[l] Reexpansion.read (fun _ => (Hilbert16.Flags.Response.reset L i bg)) ((lowerPoint i ∘ uncurry γ)) := h.exacts.mono fun _ h => (reset_here h).symm
  exact ((H.formula hs).shift hb).comp (f := fun _ => (Hilbert16.Flags.Response.reset L i bg)) (x := (lowerPoint i ∘ uncurry γ)) h.reset
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Active.curve_maps (h : Active H bg y) (hs : samples L i (uncurry γ) place bg F S l) :
    ExpBound l H.masks.V (liveMap L i bg S ∘ uncurry γ) ∧ ExpBound l H.masks.V (F ∘ uncurry γ) := by
  have hv := (h.curve_formula hs).pair 1 |>.exp
  refine ⟨(hv.size 1 le_rfl).of_le (.of_forall fun _ => (norm_iteratedFDeriv_one ..).ge),
    (hv.size 0 (by omega)).of_le ?_⟩
  filter_upwards [h.exacts,(H.equivalent.mp hs).2] with x hx hh
  rw [norm_iteratedFDeriv_zero]
  exact (congrArg norm ((hh.self_of_nhds _ hx rfl).trans (congrArg S.live (reset_here hx)).symm)).le
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Active.curve_loss (h : Active H bg y) (hs : samples L i (uncurry γ) place bg F S l)
    (hp : H.masks.Surplus U) (a : ℝ) : Rate l U a (fun x =>
      liveMap L i bg S (uncurry γ x) - (frozenMap L i bg S (uncurry γ x)).restrictScalars ℝ) := by
  have hc := h.curve_formula hs
  apply ((hp.loss (hc.pair 1) a).bound 1 le_rfl).of_le
  filter_upwards [(hc.pair 1).exp.regular,hc.hol] with x hx hh
  rw [norm_iteratedFDeriv_one]
  have hd := (hx.differentiableAt (by simp)).hasFDerivAt.sub
    (hh.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  exact (congrArg norm hd.fderiv).ge
theorem Sliding.differential (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg F S l) :
    ∀ᶠ x in l,DifferentiableAt ℝ (F ∘ γ x.1) x.2 ∧
      (∀ d,fderiv ℝ (F ∘ γ x.1) x.2 d = liveMap L i bg S (uncurry γ x) (0,velocity γ d x)) ∧
      ∀ v,sense L bg v F (uncurry γ x) = liveMap L i bg S (uncurry γ x) v := by
  have hc := h.curve_formula hs
  filter_upwards [hg.valid,hg.smooth,h.exacts,(H.equivalent.mp hs).2,
    (h.reset.pair 1).exp.regular,(hc.pair 1).exp.regular] with x hy hw hb he hr hd
  have hv := hd.differentiableAt (by simp)
  let u : E → (Point n Y) := fun t => ((((lowerPoint i ∘ uncurry γ)) x).1,(γ x.1 t).2)
  have hu : u x.2 = ((lowerPoint i ∘ uncurry γ)) x := rfl
  have du : HasFDerivAt u ((0 : E →L[ℝ] (Fin (n+1) → ℂ)).prod (fderiv ℝ (Prod.snd ∘ γ x.1) x.2)) x.2 :=
    (hasFDerivAt_const _ _).prodMk hw.hasFDerivAt
  have ht : Tendsto ((reset L i bg) ∘ u) (𝓝 x.2) (𝓝 (((lowerPoint i ∘ uncurry γ)) x)) := by
    have hh : (reset L i bg) (((lowerPoint i ∘ uncurry γ)) x) = ((lowerPoint i ∘ uncurry γ)) x := reset_here hb
    simpa only [hh] using hr.continuousAt.tendsto.comp (hu ▸ du.continuousAt.tendsto)
  have eq : F ∘ γ x.1 =ᶠ[𝓝 x.2] (S.live ∘ (reset L i bg)) ∘ u := by
    filter_upwards [hy,ht.eventually he] with t hv ht
    apply ht _ hv.1
    change lowerPoint i (γ x.1 t) = lowerPoint i (L.rebuild bg (u t))
    conv_lhs => rw [← hv.1.fixed]
    apply L.lower_rebuild
    · intro j hj ha
      exact (hv.2 j hj ha).trans (if_pos hj).symm
    rfl
  have hh := (hv.hasFDerivAt.comp x.2 du).congr_of_eventuallyEq eq
  exact ⟨hh.differentiableAt,fun d => congrArg (fun A : E →L[ℝ] ℂ => A d) hh.fderiv,
    fun v => sense_reads v hb rfl he hr.continuousAt hv⟩
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Sliding
section -- module Hilbert16.Flags.Variations.Response
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {d : E} {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → E → Point n (ι → ℂ)}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
public def response (L : Layout f m n) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (F : (Point n (ι → ℂ)) → ℂ) (z : (Point n (ι → ℂ))) (v : ((ι → ℂ))) := ∑ k,v k * sense L bg (0,Pi.single k 1) F z
set_option maxHeartbeats 1000000 in
theorem Sliding.response (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg F S l) (hu : Tendsto U l atTop)
    (hp : H.masks.Surplus U) (hv : ExpBound l U (velocity γ d)) (a : ℝ) :
    Rate l U a (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - response L bg F (uncurry γ x) (velocity γ d x)) := by
  let C := fun x => liveMap L i bg S (uncurry γ x) - (frozenMap L i bg S (uncurry γ x)).restrictScalars ℝ
  let c : ℝ := 1+Fintype.card ι
  obtain ⟨b,_,hb⟩ := growth_rate hu hv
  have hc : Rate l U (a-b) C := h.curve_loss hs hp (a-b)
  have hk : Rate l U (a-b) (fun x => c*‖C x‖) := by
    simpa only [zero_add] using (Rate.const hu c).product hc (v:=fun x => c*‖C x‖)
      (.of_forall fun _ => by simp [norm_mul])
  rw [← sub_add_cancel a b]
  apply hk.product hb
  filter_upwards [hg.differential h hs] with x hx
  simp only [hx.2.1,Response.response,hx.2.2,Real.norm_of_nonneg (show 0 ≤ c*‖C x‖ by unfold c; positivity)]
  exact columns_gap (liveMap L i bg S (uncurry γ x)) (frozenMap L i bg S (uncurry γ x)) (velocity γ d x)
theorem Sliding.responds (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg F S l) (hu : Tendsto U l atTop)
    (hp : H.masks.Surplus U) (hc : CostsAtMost l H.masks.V U)
    (hv : ExpBound l U (velocity γ d)) {w : κ × E → ((ι → ℂ))}
    (he : ∀ a,Rate l U a (velocity γ d - w)) (a : ℝ) :
    Rate l U a (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - Response.response L bg F (uncurry γ x) (w x)) := by
  let r := fun x => Response.response L bg F (uncurry γ x)
  have hr : Rate l U a (fun x => r x (velocity γ d x) - r x (w x)) := by
    let A := liveMap L i bg S ∘ uncurry γ
    let c : ℝ := Fintype.card ι
    have hA : ExpBound l U A := hc.growth H.masks.large (h.curve_maps hs).1
    have hk : ExpBound l U (fun x => c*‖A x‖) := (ExpBound.const hu c).prod hA
      (.of_forall fun _ => by simp [norm_mul])
    obtain ⟨b,_,hb⟩ := growth_rate hu hk
    rw [← show b+(a-b)=a by ring]
    apply hb.product (he (a-b))
    filter_upwards [hg.differential h hs] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ c*‖A x‖ by unfold c; positivity)]
    have eq : r x (velocity γ d x) - r x (w x) = columns (A x) ((velocity γ d - w) x) := by
      simp only [r,Response.response,hx.2.2,columns,A,comp_apply,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [eq];exact columns_bound ..
  apply ((hg.response h hs hu hp hv a).add hr hu).congr
  exact .of_forall fun _ => sub_add_sub_cancel _ _ _
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Response
section -- module Hilbert16.Flags.Variations.Constraint
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {d : E} {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → E → Point n (ι → ℂ)}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
open Spectrum
variable {D : Tree n (ι → ℂ) (n+1)} {Z : κ × E → ℂ}
  {q : ℕ}
theorem Sliding.on_shell (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg (Tree.root (D.centralBranch (q+1))) S l) (hz : Tendsto ((Complex.re ∘ Z)) l atTop)
    (hp : H.masks.Surplus ((Complex.re ∘ Z))) (hv : ExpBound l ((Complex.re ∘ Z)) (velocity γ d))
    (hf : ∀ᶠ x in l,∀ᶠ t in 𝓝 x.2,(Tree.root (D.centralBranch (q+1))) (γ x.1 t) = 0) :
    Grade.dot (fun j x => velocity γ d x j) (GraphTangent.readings L bg D q (uncurry γ))
      ∈ (valueGrade hz).flat := by
  intro a
  apply (hg.response h hs hz hp hv a).neg.congr
  filter_upwards [hf] with x hx
  have ht : (Tree.root (D.centralBranch (q+1))) ∘ γ x.1 =ᶠ[𝓝 x.2] fun _ => 0 := hx
  rw [ht.fderiv_eq,fderiv_const_apply,zero_apply,zero_sub,neg_neg]
  simp only [Grade.dot,Finset.sum_apply,Pi.mul_apply,GraphTangent.readings,comp_apply,Response.response]
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Constraint
section -- module Hilbert16.Flags.Variations.Following
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {d : E} {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → E → Point n (ι → ℂ)}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
open Spectrum
variable {T : GraphTangent n ι} {P : Profile n ι} {Z s : κ × E → ℂ}
lemma velocity_prices (hz : Tendsto ((Complex.re ∘ Z)) l atTop)
    (he : ∀ j,(valueGrade hz).Priced (fun x => velocity γ d x j)) : ExpBound l ((Complex.re ∘ Z)) (velocity γ d) := by
  have hv (j) : ExpBound l ((Complex.re ∘ Z)) (fun x => velocity γ d x j) := by
    obtain ⟨a,ha⟩ := he j
    exact ⟨-(a-1),ha _ (sub_one_lt _)⟩
  obtain ⟨c,_,hc⟩ := ExpBound.common hz hv
  exact ⟨c,hc.mono fun _ hx => (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr hx⟩
public structure Following (H : Site L i (uncurry γ) place l) (bg : Fin (n+1) → ((ι → ℂ)) → ℂ)
    (y : ((ι → ℂ))) (Z s : κ × E → ℂ) (T : GraphTangent n ι) (d : E) : Prop where
  sliding : Sliding L i bg l γ
  active : Active H bg y
  large : Tendsto (Complex.re ∘ Z) l atTop
  surplus : H.masks.Surplus (Complex.re ∘ Z)
  cost : CostsAtMost l H.masks.V (Complex.re ∘ Z)
  growth : ExpBound l (Complex.re ∘ Z) (velocity γ d)
  projection : ∀ j,(fun x => velocity γ d x j)-s*T.velocities i.val (uncurry γ) j ∈ (valueGrade large).flat
theorem Sliding.follows (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hz : Tendsto ((Complex.re ∘ Z)) l atTop) (hp : H.masks.Surplus ((Complex.re ∘ Z))) (hc : CostsAtMost l H.masks.V ((Complex.re ∘ Z)))
    (hv : ExpBound l ((Complex.re ∘ Z)) (velocity γ d)) {u : ((ι → ℂ))}
    (hs : P.OnShell L bg i.val (uncurry γ) hz (fun j x => velocity γ d x j))
    (ho : ∀ᶠ x in l,velocity γ d x - s x • u ∈ P.offsets) :
    Following H bg y Z s (P.motion L bg u) d := by
  refine ⟨hg,h,hz,hp,hc,hv,?_⟩
  have he := hs.project (I:=Unit) (fun _ => s) (fun _ => u) (ho.mono fun x hx => by
    simp only [Fintype.sum_unique]
    exact hx)
  simpa only [Fintype.sum_unique] using he
variable (h : Following H bg y Z s T d) (hs : samples L i (uncurry γ) place bg F S l)
include h hs
theorem Following.smooth : ∀ᶠ x in l,DifferentiableAt ℝ (F ∘ γ x.1) x.2 :=
  (h.sliding.differential h.active hs).mono fun _ h => h.1
theorem Following.grows : ExpBound l ((Complex.re ∘ Z)) (F ∘ uncurry γ) :=
  h.cost.growth H.masks.large (h.active.curve_maps hs).2
theorem Following.slow (hc : CostsLess l H.masks.V ((Complex.re ∘ Z))) : Rate l ((Complex.re ∘ Z)) 0 (F ∘ uncurry γ) :=
  hc.slow H.masks.large (h.active.curve_maps hs).2
theorem Following.defect (a : ℝ) :
    Rate l ((Complex.re ∘ Z)) a (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - s x*T.sense L bg (i.val+1) F (uncurry γ x)) := by
  let w := fun x j => s x*T.row i.val j (uncurry γ x)
  have hw (b : ℝ) : Rate l ((Complex.re ∘ Z)) b (velocity γ d-w) := by
    intro c hc
    filter_upwards [eventually_all.mpr fun j => h.projection j b c hc] with x hx
    exact (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr hx
  apply (h.sliding.responds h.active hs h.large h.surplus h.cost h.growth hw a).congr
  exact .of_forall fun x => by simp only [response,w,GraphTangent.sense,Finset.sum_apply,Pi.mul_apply,Finset.mul_sum,mul_assoc]
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Following
section -- module Hilbert16.Flags.Variations.GradientLimit
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Response
open Implicit DiscEstimate
variable {κ : Type} {l : Filter κ} {U : κ → ℝ} {c : ℂ} {A : κ → ℂ →L[ℝ] ℂ}
    {g : κ → ℂ}
lemma real_columns (B : ℂ →L[ℝ] ℂ) :
    B = B 1 • Complex.ofRealCLM.comp Complex.reCLM +
      B Complex.I • Complex.ofRealCLM.comp Complex.imCLM := by
  ext z
  change B z = B 1*(z.re:ℂ)+B Complex.I*(z.im:ℂ)
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul,Complex.re_add_im]
  nth_rw 1 [he]
  rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  ring
theorem gradient_of_columns
    (h₁ : Tendsto (fun x => A x 1) l (𝓝 c))
    (h₂ : Tendsto (fun x => A x Complex.I) l (𝓝 (Complex.I*c))) :
    Tendsto A l (𝓝 (gradient c)) := by
  have h := (h₁.smul_const (Complex.ofRealCLM.comp Complex.reCLM)).add
    (h₂.smul_const (Complex.ofRealCLM.comp Complex.imCLM))
  rw [real_columns (gradient c)]
  simp only [DiscEstimate.gradient,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one,mul_comm c Complex.I]
  exact h.congr' (.of_forall fun x => (real_columns (A x)).symm)
lemma gradient_column (d : ℂ) (hu : Tendsto U l atTop) (hg : Tendsto g l (𝓝 c))
    (he : Rate l U 2 (fun x => A x d - d*g x)) :
    Tendsto (fun x => A x d) l (𝓝 (d*c)) := by
  have hz : Tendsto (fun x => A x d - d*g x) l (𝓝 0) := squeeze_zero_norm'
    (he 1 (by norm_num)) (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (by norm_num : -(1:ℝ)<0)))
  simpa only [sub_add_cancel,zero_add] using hz.add (hg.const_mul d)
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.GradientLimit
section -- module Hilbert16.Flags.Variations.Gradient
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
variable {T : GraphTangent n ι} {Z : κ × ℂ → ℂ} {c : ℂ}
theorem Following.gradient (h : ∀ d ∈ ({1,Complex.I} : Set ℂ),Following H bg y Z (fun _ => d) T d)
    (hs : samples L i (uncurry γ) place bg F S l)
    (ht : Tendsto (T.sense L bg (i.val+1) F ∘ uncurry γ) l (𝓝 c)) :
    Tendsto (fun x => fderiv ℝ (F ∘ γ x.1) x.2) l (𝓝 (DiscEstimate.gradient c)) := by
  have hd (d) (hm : d ∈ ({1,Complex.I} : Set ℂ)) :
      Tendsto (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d) l (𝓝 (d*c)) :=
    gradient_column d (h d hm).large ht ((h d hm).defect hs 2)
  exact gradient_of_columns (by simpa only [one_mul] using hd 1 (by simp)) (hd Complex.I (by simp))
end Hilbert16.Flags.Response
end
end -- module Hilbert16.Flags.Variations.Gradient
section -- module Hilbert16.Flags.ProfileFollows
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
open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {d : ℂ}
theorem Guarded.solved_shell (hp : P.Guarded L bg i (uncurry γ) t e) (h : Active H bg c)
    (hg : Sliding L i bg e γ) (hz : Tendsto (Complex.re ∘ Z) e atTop)
    (hu : ((H.masks)).Surplus (Complex.re ∘ Z)) (hc : CostsAtMost e ((H.masks)).V (Complex.re ∘ Z)) (hv : ExpBound e (Complex.re ∘ Z) (Response.velocity γ d))
    (hs : ∀ᶠ x in e,∀ᶠ t in 𝓝 x.2,P.solves (i.val+1) (γ x.1 t)) :
    P.OnShell L bg i.val (uncurry γ) hz (fun j x => Response.velocity γ d x j) := by
  refine hp.shell hz hc h ?_
  induction P with
  | empty => trivial
  | step P w D ih =>
    refine ⟨ih hp.1 (hs.mono fun _ hs => hs.mono fun _ h => h.1),?_⟩
    exact hg.on_shell h hp.2.1.choose_spec hz hu hv (hs.mono fun _ hs => hs.mono fun _ h => h.2)
theorem Guarded.follows (hp : P.Guarded L bg i (uncurry γ) t e) (h : Active H bg c)
    (hg : Sliding L i bg e γ) (hz : Tendsto (Complex.re ∘ Z) e atTop)
    (hu : ((H.masks)).Surplus (Complex.re ∘ Z)) (hc : CostsAtMost e ((H.masks)).V (Complex.re ∘ Z)) (hv : ExpBound e (Complex.re ∘ Z) (Response.velocity γ d))
    (hs : ∀ᶠ x in e,∀ᶠ t in 𝓝 x.2,P.solves (i.val+1) (γ x.1 t))
    (ho : ∀ᶠ x in e,Response.velocity γ d x - d • v ∈ P.offsets) :
    Following H bg c Z (fun _ => d) (P.motion L bg v) d :=
  hg.follows h hz hu hc hv (hp.solved_shell h hg hz hu hc hv hs) ho
theorem gradient_error (h : ∀ d,Following H bg c Z (fun _ => d) (P.motion L bg v) d)
    (hf : samples L i (uncurry γ) t bg (D.centralBranch (i.val+1)).root S e) :
    Tendsto (fun x => fderiv ℝ ((D.centralBranch (i.val+1)).root ∘ γ x.1) x.2 -
      DiscEstimate.gradient (P.slope L bg v D i (uncurry γ x))) e (𝓝 0) := by
  let A := fun x : κ × ℂ => fderiv ℝ ((D.centralBranch (i.val+1)).root ∘ γ x.1) x.2 -
      DiscEstimate.gradient (P.slope L bg v D i (uncurry γ x))
  have ht (d) : Tendsto (fun x => A x d) e (𝓝 0) := by
    have ha := (h d).defect hf 2
    have hb := Real.tendsto_exp_atBot.comp ((h d).large.const_mul_atTop_of_neg (by norm_num : -(1:ℝ)<0))
    have he := squeeze_zero_norm' (ha 1 (by norm_num)) hb
    refine he.congr' (.of_forall fun x => ?_)
    change _ - d*P.slope L bg v D i (uncurry γ x) = _ - P.slope L bg v D i (uncurry γ x)*d
    rw [mul_comm];rfl
  have he := gradient_of_columns (A:=A) (ht 1) (by simpa only [mul_zero] using ht Complex.I)
  have h₀ : DiscEstimate.gradient 0 = 0 := by ext t;change (0:ℂ)*t = 0;exact zero_mul t
  rw [h₀] at he;exact he
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileFollows
section -- module Hilbert16.Flags.ArcSpeed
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
open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
public def Captured (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (v : ((ι → ℂ))) (a : κ → (Point n (ι → ℂ))) (e : Filter (κ × ℂ)) :=
  ∀ᶠ x in e,∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i (a x.1)) x.2) r
theorem Captured.derivative (hc : P.Captured L bg i v a e) (hp : P.Healthy bg J) :
    ∀ᶠ x in e,DifferentiableAt ℝ (Prod.snd ∘ ((fun x => P.arc L bg i v (a x))) x.1) x.2 ∧
      ∀ d,Response.velocity ((fun x => P.arc L bg i v (a x))) d x = fderiv ℝ (P.restore L bg (i.val+1)) (((fun x : κ × ℂ => lowerPoint i ((uncurry ((fun x => P.arc L bg i v (a x)))) x))) x) (0,d • v) := by
  filter_upwards [hc,hp.localRoot,(hp.live.exp 1).regular] with x hh hs hd
  obtain ⟨r,hr⟩ := hh
  have he := hr.translate hs (arc_free (P:=P) (L:=L) (bg:=bg) (i:=i) (v:=v) (a x.1) x.2) rfl
  let A := (ContinuousLinearMap.id ℂ ℂ).smulRight ((0,v) : (Point n (ι → ℂ)))
  have ha : HasFDerivAt (shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x)) (A.restrictScalars ℝ) x.2 := by
    have heq : shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x) = fun z => ((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x+A z := by
      funext z;ext <;> simp [shift,A]
    rw [heq];exact ((A.restrictScalars ℝ).hasFDerivAt).const_add _
  let u := shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x) x.2
  let g := fun z => shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x) z+(((fun x : κ × ℂ => lowerPoint i ((uncurry ((fun x => P.arc L bg i v (a x)))) x))) x-u)
  have hg : HasFDerivAt g (A.restrictScalars ℝ) x.2 := ha.add_const _
  have ht : g x.2 = ((fun x : κ × ℂ => lowerPoint i ((uncurry ((fun x => P.arc L bg i v (a x)))) x))) x := by simp [g,u]
  have he' : Prod.snd ∘ ((fun x => P.arc L bg i v (a x))) x.1 =ᶠ[𝓝 x.2] (P.restore L bg (i.val+1)) ∘ g := he.comp_tendsto ha.continuousAt.tendsto
  have hz : HasFDerivAt (P.restore L bg (i.val+1)) (fderiv ℝ (P.restore L bg (i.val+1)) (((fun x : κ × ℂ => lowerPoint i ((uncurry ((fun x => P.arc L bg i v (a x)))) x))) x)) (g x.2) := by
    rw [ht];exact (hd.differentiableAt (by simp)).hasFDerivAt
  have hv := (hz.comp x.2 hg).congr_of_eventuallyEq he'
  refine ⟨hv.differentiableAt,fun d => ?_⟩
  rw [Response.velocity,hv.fderiv]
  change fderiv ℝ (P.restore L bg (i.val+1)) (((fun x : κ × ℂ => lowerPoint i ((uncurry ((fun x => P.arc L bg i v (a x)))) x))) x) (d • (0,v)) = _
  rw [show d • ((0,v) : (Point n (ι → ℂ))) = (0,d • v) by simp]
theorem Captured.growth (hc : P.Captured L bg i v a e) (hp : P.Healthy bg J) (d : ℂ) :
    ExpBound e ((J.masks)).V (Response.velocity ((fun x => P.arc L bg i v (a x))) d) := by
  have hv := (hp.live.exp 1).size 1 le_rfl
  refine hv.prod (ExpBound.const J.large ((0,d • v) : (Point n (ι → ℂ)))) ?_
  filter_upwards [hc.derivative hp] with x hx
  rw [hx.2,norm_iteratedFDeriv_one]
  exact ContinuousLinearMap.le_opNorm _ _
theorem Captured.slide (hc : P.Captured L bg i v a e) (hp : P.Healthy bg J) : Sliding L i bg e ((fun x => P.arc L bg i v (a x))) := by
  refine ⟨.of_forall fun x => .of_forall fun t => ⟨L.rebuild_balanced _ _,?_⟩,(hc.derivative hp).mono fun _ h => h.1⟩
  intro j _ hj
  change L.regenerated bg j _ = L.regenerated bg j _; rw [L.regenerated_free bg hj,L.regenerated_free bg hj]
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ArcSpeed
section -- module Hilbert16.Flags.Variations.Direction
noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {n : ℕ} {P : Profile n ι} {F : E → ι → ℂ} {a : E}
    {A : E →L[ℝ] (ι → ℂ)} {y v : ι → ℂ} {d c z : ℂ}
theorem direction_offset (h : HasFDerivAt F A a) (hm : ∀ᶠ x in 𝓝 a,F x ∈ P.offsets)
    (w : E) : A w ∈ P.offsets := by
  let g := fun t : ℝ => a+t • w
  have hg : HasDerivAt g w 0 := by
    simpa [g] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add a
  have hz : g 0 = a := by simp [g]
  exact deriv_offset (h.comp_hasDerivAt_of_eq 0 hg hz.symm)
    ((hz ▸ hg.continuousAt.tendsto).eventually hm)
theorem shift_offset {G : ℂ → ι → ℂ} (hg : DifferentiableAt ℝ G z)
    (hm : ∀ᶠ t in 𝓝 z,G t - (y + (t-c) • v) ∈ P.offsets)
    (d : ℂ) : fderiv ℝ G z d - d • v ∈ P.offsets := by
  have hd := (((hasFDerivAt_id (𝕜:=ℝ) z).sub_const c).smul_const v).const_add y
  exact direction_offset (hg.hasFDerivAt.sub hd) hm d
theorem velocity_offset {l : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι → ℂ)}
    (hg : ∀ᶠ x in l,DifferentiableAt ℝ (Prod.snd ∘ γ x.1) x.2)
    (hm : ∀ᶠ x in l,∃ y c,∀ᶠ t in 𝓝 x.2,(γ x.1 t).2 - (y + (t-c) • v) ∈ P.offsets) :
    ∀ᶠ x in l,∀ d,Response.velocity γ d x - d • v ∈ P.offsets := by
  filter_upwards [hg,hm] with x hg hm
  obtain ⟨_,_,hm⟩ := hm
  exact shift_offset hg hm
end Hilbert16.Flags.Layout.Profile
end
end -- module Hilbert16.Flags.Variations.Direction
section -- module Hilbert16.Flags.ArcFollow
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
open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
omit [Fintype ι] in
theorem lower_point (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (u : (Point n (ι → ℂ))) (b : ((ι → ℂ))) (i : Fin (n+1)) :
    lowerPoint i (point L bg (lowerPoint i u) b) = lowerPoint i (point L bg u b) :=
  L.lower_rebuild (fun _ hj _ => if_pos hj) rfl
theorem arc_continuous {w : ℂ} {R : ℝ} (h : P.Capture L bg (i.val+1) (shift v (lowerPoint i u) w) R)
    (ha : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (P.arc L bg i v u w).2) :
    ContinuousAt (P.arc L bg i v u) w := by
  have hh : ContinuousAt (shift v (lowerPoint i u)) w := by unfold shift;fun_prop
  exact (L.rebuild_analytic bg (w:=(u.1,(P.restore L bg (i.val+1)) (shift v (lowerPoint i u) w))) ha).continuousAt.comp_of_eq
    (continuousAt_const.prodMk (h.continuous.comp hh)) rfl
set_option maxHeartbeats 1800000 in
theorem Captured.solves (hr : P.Captured L bg i v a e) (h : Active J bg c) (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t e) :
    ∀ᶠ x in e,∀ᶠ w in 𝓝 x.2,P.solves (i.val+1) (((fun x => P.arc L bg i v (a x))) x.1 w) := by
  filter_upwards [hr,h.late,hg.agree] with x hr ha he
  obtain ⟨r,hr⟩ := hr
  have ht : ContinuousAt (shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x)) x.2 := by unfold shift;fun_prop
  have hc : ContinuousAt (lowerPoint i ∘ ((fun x => P.arc L bg i v (a x))) x.1) x.2 :=
    (lowerPoint_analytic i _).continuousAt.comp (arc_continuous hr ha)
  filter_upwards [hc.eventually he,ht.eventually hr.near] with w he hh
  let b := (P.restore L bg (i.val+1)) (shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x) w)
  have hd := he _ _ (L.rebuild_balanced bg ((((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x).1,b)) (L.rebuild_balanced bg ((a x.1).1,b))
    (lower_point L bg (a x.1) b i) rfl
  exact hd.mp hh.2
theorem Captured.offset (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J) :
    ∀ᶠ x in e,∀ d,Response.velocity ((fun x => P.arc L bg i v (a x))) d x - d • v ∈ P.offsets := by
  refine velocity_offset (hr.slide hp).smooth ?_
  filter_upwards [hr] with x hh
  obtain ⟨r,hr⟩ := hh
  have ht : ContinuousAt (shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x)) x.2 := by unfold shift;fun_prop
  refine ⟨(a x.1).2,0,?_⟩
  filter_upwards [ht.eventually hr.near] with w hw
  rw [sub_zero];exact hw.1
theorem Captured.follows (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J)
    (h : Active J bg c) (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t e) (hz : Tendsto (Complex.re ∘ Z) e atTop)
    (hu : ((J.masks)).Surplus (Complex.re ∘ Z)) (hc : CostsAtMost e ((J.masks)).V (Complex.re ∘ Z)) (d : ℂ) :
    Following J bg c Z (fun _ => d) (P.motion L bg v) d :=
  hg.follows h (hr.slide hp) hz hu hc (hc.growth J.large (hr.growth hp d)) (hr.solves h hg)
    ((hr.offset hp).mono fun _ h => h d)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ArcFollow
section -- module Hilbert16.Flags.ProfileSlide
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
variable {w : Point n (ι→ℂ)} {t : ℂ} {r : ℝ}
public def slide (u w : (Point n (ι → ℂ))) (t : ℂ) (p : (Point n (ι → ℂ)) × ℂ) := (p.1+(w-u),p.2-t)
theorem slide_analytic (p : (Point n (ι → ℂ)) × ℂ) : AnalyticAt ℂ (slide u w t) p :=
  (analyticAt_fst.add analyticAt_const).prod (analyticAt_snd.sub analyticAt_const)
omit [Fintype ι] in
theorem slide_here : slide u w t (u,t) = (w,0) := by simp [slide]
omit [Fintype ι] in
theorem shift_slide (p : (Point n (ι → ℂ)) × ℂ) :
    uncurry (shift v) (slide u w t p) = shift v p.1 p.2+(w-shift v u t) := by
  refine Prod.ext rfl ?_
  change p.1.2+(w.2-u.2)+(p.2-t) • v = p.1.2+p.2 • v+(w.2-(u.2+t • v))
  rw [sub_smul];abel
theorem Capture.pivot (h : P.Capture L bg q (shift v u t) r)
    (hs : P.Section L bg q w ((P.restore L bg q) (shift v u t)) (P.restore L bg q))
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (hw : w.2 = (P.restore L bg q) (shift v u t)) :
    (pivot L bg q D v (P.restore L bg q)) =ᶠ[𝓝 (u,t)] (pivot L bg q D v (P.restore L bg q)) ∘ slide u w t := by
  have ht := h.translate hs he hw
  filter_upwards [(shift_analytic v (u,t)).continuousAt.eventually ht] with p hp
  have hd : ∀ j,¬L.dep j → p.1.1 j = (slide u w t p).1.1 j := by
    intro j hj
    change p.1.1 j = p.1.1 j+(w.1 j-u.1 j)
    rw [he j hj,sub_self,add_zero]
  change (D.centralBranch q).root (point L bg p.1 ((P.restore L bg q) (uncurry (shift v) p))) =
    (D.centralBranch q).root (point L bg (slide u w t p).1 ((P.restore L bg q) (uncurry (shift v) (slide u w t p))))
  rw [hp,shift_slide,point_eq hd];rfl
theorem Capture.smooth_pivot (h : P.Capture L bg q (shift v u t) r)
    (hs : P.Section L bg q w ((P.restore L bg q) (shift v u t)) (P.restore L bg q))
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (hw : w.2 = (P.restore L bg q) (shift v u t))
    {k : ℕ} (hk : ContDiffAt ℝ k (Profile.pivot L bg q D v (P.restore L bg q)) (w,0)) : ContDiffAt ℝ k (Profile.pivot L bg q D v (P.restore L bg q)) (u,t) := by
  have ht : ContDiffAt ℝ k (slide u w t) (u,t) := (slide_analytic _).restrictScalars.contDiffAt
  rw [← slide_here (u:=u) (t:=t)] at hk
  exact (hk.comp _ ht).congr_of_eventuallyEq (h.pivot hs he hw)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ProfileSlide
section -- module Hilbert16.Flags.ArcJacobian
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
open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
theorem Captured.pivot_smooth (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J)
    (h : Active J bg c) (hf : samples L i (uncurry ((fun x => P.arc L bg i v (a x)))) t bg (Tree.root (D.centralBranch (i.val+1))) S e) (k : ℕ) :
    ∀ᶠ x in e,ContDiffAt ℝ k (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x,x.2) := by
  have hk := ((hp.equation h hf v).exp k).regular
  filter_upwards [hr,hp.localRoot,hk] with x hh hs hk
  obtain ⟨r,hr⟩ := hh
  exact hr.smooth_pivot hs (arc_free (P:=P) (bg:=bg) (i:=i) (v:=v) (a x.1) x.2) rfl hk
set_option maxHeartbeats 1500000 in
theorem Captured.pivot_reads (hr : P.Captured L bg i v a e) (h : Active J bg c)
    (hf : samples L i (uncurry ((fun x => P.arc L bg i v (a x)))) t bg (Tree.root (D.centralBranch (i.val+1))) S e) :
    ∀ᶠ x in e,(fun w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x,w)) =ᶠ[𝓝 x.2] (Tree.root (D.centralBranch (i.val+1))) ∘ ((fun x => P.arc L bg i v (a x))) x.1 := by
  filter_upwards [hr,h.late,(J.equivalent.mp hf).2] with x hr ha he
  obtain ⟨r,hr⟩ := hr
  have hc : ContinuousAt (lowerPoint i ∘ ((fun x => P.arc L bg i v (a x))) x.1) x.2 :=
    (lowerPoint_analytic i _).continuousAt.comp (arc_continuous hr ha)
  filter_upwards [hc.eventually he] with w he
  let b := (P.restore L bg (i.val+1)) (shift v (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x) w)
  exact (he _ (L.rebuild_balanced bg ((((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x).1,b)) (lower_point L bg (a x.1) b i)).trans
    (he _ (L.rebuild_balanced bg ((a x.1).1,b)) rfl).symm
theorem Captured.jacobian (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J)
    (h : Active J bg c) (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t e) (hf : samples L i (uncurry ((fun x => P.arc L bg i v (a x)))) t bg (Tree.root (D.centralBranch (i.val+1))) S e) :
    Tendsto (fun x => ds (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x,x.2) - DiscEstimate.gradient (P.slope L bg v D i ((uncurry ((fun x => P.arc L bg i v (a x)))) x))) e (𝓝 0) := by
  have hd := gradient_error (hr.follows hp h hg ((J.masks)).phase_large ((J.masks)).surplus ((J.masks)).affordable) hf
  refine hd.congr' ?_
  filter_upwards [hr.pivot_reads h hf,hr.pivot_smooth hp h hf 1] with x he hk
  have hu : fderiv ℝ (fun w => (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x,w)) x.2 = ds (pivot L bg (i.val+1) D v (P.restore L bg (i.val+1))) (((fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))) x,x.2) :=
    ((hk.differentiableAt (by simp)).hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right _ _)).fderiv
  rw [← he.fderiv_eq,hu]
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ArcJacobian
section -- module Hilbert16.Flags.ArcLipschitz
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
open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
variable {p₀ : ℂ} {W : DiscEstimate.Window p₀}
    {μ : Filter κ} {R S₁ r₁ : κ → ℝ}
variable {H₀ : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t (discs μ R)}
public def speed (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (i : Fin (n+1))
    (v : ((ι → ℂ))) (x : (Point n (ι → ℂ))) (j : ι) := (P.motion L bg v).row i.val j x
variable {C : ℝ} {d : ℂ}
theorem bounded_speed (h : Following H bg c Z (fun _ => d) (P.motion L bg v) d)
    (hd : ‖d‖ = 1) (hC : 0 ≤ C) (hb : ∀ᶠ x in e,‖P.speed L bg i v (uncurry γ x)‖ ≤ C) :
    ∀ᶠ x in e,‖Response.velocity γ d x‖ ≤ C+1 := by
  have he := eventually_all.mpr fun j => h.projection j 1 0 (by norm_num)
  filter_upwards [he,hb] with x he hb
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j => ?_
  let y := P.speed L bg i v (uncurry γ x) j
  have h₁ : ‖Response.velocity γ d x j - d*y‖ ≤ 1 := by
    simpa only [neg_zero,zero_mul,Real.exp_zero,Pi.sub_apply,Pi.mul_apply,velocities,comp_apply,y,speed] using he j
  have h₂ : ‖d*y‖ ≤ C := by
    rw [norm_mul,hd,one_mul]
    exact (norm_le_pi_norm _ j).trans hb
  linarith [norm_sub_norm_le (Response.velocity γ d x j) (d*y)]
theorem column_bound (T : ℂ →L[ℝ] ((ι → ℂ))) (ha : ‖T 1‖ ≤ C) (hb : ‖T Complex.I‖ ≤ C) : ‖T‖ ≤ 2*C := by
  have hc : 0 ≤ C := (norm_nonneg _).trans ha
  refine T.opNorm_le_bound (by positivity) fun z => ?_
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul,Complex.re_add_im]
  nth_rw 1 [he]
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul (Complex.abs_re_le_norm z) ha (norm_nonneg _) (norm_nonneg z),
    mul_le_mul (Complex.abs_im_le_norm z) hb (norm_nonneg _) (norm_nonneg z)]
theorem Captured.lipschitz (hr : P.Captured L bg i v a (discs μ R)) (hp : P.Healthy bg H₀)
    (h : Active H₀ bg c) (hg : P.Guarded L bg i (uncurry ((fun x => P.arc L bg i v (a x)))) t (discs μ R))
    (hC : 0 ≤ C) (hb : ∀ᶠ x in (discs μ R),‖P.speed L bg i v ((uncurry ((fun x => P.arc L bg i v (a x)))) x)‖ ≤ C) :
    ∀ᶠ x in μ,∀ w z,‖w‖ ≤ R x → ‖z‖ ≤ R x → ‖(((fun x => P.arc L bg i v (a x))) x z).2-(((fun x => P.arc L bg i v (a x))) x w).2‖ ≤ 2*(C+1)*‖z-w‖ := by
  have hv := hr.follows hp h hg H₀.masks.phase_large H₀.masks.surplus H₀.masks.affordable
  have h₁ := bounded_speed (hv 1) norm_one hC hb
  have h₂ := bounded_speed (hv Complex.I) Complex.norm_I hC hb
  filter_upwards [discs.every.mp ((hr.slide hp).smooth.and (h₁.and h₂))] with x hx w z hw hz
  have he (w : ℂ) (hw : w ∈ Metric.closedBall 0 (R x)) := hx w (mem_closedBall_zero_iff.mp hw)
  exact (convex_closedBall (0:ℂ) (R x)).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (he t ht).1) (fun t ht => column_bound _ (he t ht).2.1 (he t ht).2.2)
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
end Profile
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ArcLipschitz
section -- module Hilbert16.Flags.Zone.Speed
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
namespace Attains
variable (S : P.Attains bg K)
public def realScene : L.TargetFamily m B (Y := Y) :=
  ⟨P.anchor,fun x => (P.place x).re,P.far,P.lower,P.background,fun x => S.line (x,(P.place x).re)⟩
public def atReal : S.realScene.Attains bg K :=
  ⟨S.test,S.line,S.real,S.control,S.margin,S.matchAt.mono fun _ h => ⟨⟨h.1.center,h.1.center,h.1.speed⟩,rfl⟩⟩
lemma real_bounds (i : Fin (n+1)) : S.realScene.ForwardBounds i :=
  S.atReal.forward_bounds (.of_forall fun _ => by simp [realScene])
include S
lemma grows (i : Fin (n+1)) : Tendsto (P.speed i) m atTop := (S.real_bounds i).grows i
lemma dep_speed (hi : L.dep i) :
    Tendsto (fun x => P.speed i x/(P.weight (L.child i) x*P.speed (L.child i) x)) m (𝓝 (L.coeff i (L.child i))) := by
  obtain ⟨M,hM⟩ := S.control B
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := P.front_packets (Metric.tendsto_nhds.mp ((P.front.forward_smooth M).dep_D_ratio hi) ε hε)
  filter_upwards [ht,hM,P.lower,S.rates,S.matchAt] with x ht hm hl hr he
  simp only [weight,← hr,← he.1.ray]
  exact ht _ hm hl
end Attains
namespace MotionGap
variable (h : P.MotionGap U δ) (S : P.Attains bg K) {J : Set Y} (T : U.Attains bg J)
include h
omit [l.NeBot] in
lemma realScene : S.realScene.MotionGap T.realScene δ := by
  refine ⟨h.anchor,IsBigO.trans ?_ h.place,h.center,h.center⟩
  refine IsBigO.of_bound' (.of_forall fun x => ?_)
  change ‖((U.place x).re:ℂ) - (P.place x).re‖ ≤ ‖U.place x-P.place x‖
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm (U.place x-P.place x)
include S T
lemma weight_ratio (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    Tendsto (fun x => U.weight i x/P.weight i x) m (𝓝 1) := by
  have ht := (h.realScene S T).path_difference S.atReal (.of_forall fun _ => by simp [Attains.realScene]) hd le_rfl
  have hu := Real.continuous_exp.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp (ht.trans_tendsto hd))
  simpa only [Real.exp_zero,Complex.zero_re,comp_def,Pi.sub_apply,Complex.sub_re,Real.exp_sub,path,Attains.realScene,weight,realPath] using hu
omit T in
lemma free_speed (hi : ¬L.dep i) (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    Tendsto (fun x => U.speed i x/P.speed i x) m (𝓝 1) := by
  have he := ((isBigO_refl (P.speed i) m).mul h.place.norm_left).trans_tendsto hd
  have ht : Tendsto (fun x => P.speed i x/U.speed i x-1) m (𝓝 0) := by
    have hv := he.const_mul 4
    rw [mul_zero] at hv
    refine squeeze_zero_norm' ?_ hv
    obtain ⟨M,hM⟩ := S.control B
    filter_upwards [P.front.forward_rates M,hM,P.front_lower,U.lower,S.rates,
      (S.grows i).eventually_ge_atTop 1,he.eventually_le_const one_pos] with x hr hm hl hu hs hp he
    have hx : ‖U.place x-P.place x‖ ≤ 1 :=
      (le_mul_of_one_le_left (norm_nonneg _) hp).trans he
    have hu' := P.step hu (show (P.place x).re-1 ≤ (U.place x).re by
      have hs := neg_le_of_abs_le ((Complex.abs_re_le_norm (U.place x-P.place x)).trans hx)
      rw [Complex.sub_re] at hs
      linarith)
    have hp := zero_lt_one.trans_le hp
    have ha : L.realPath (U.anchor x) (U.background x) i = L.realPath (P.anchor x) (S.test x) i := by
      rw [h.anchor]
      exact funext fun v => congrArg Complex.re (L.free_path_independent _ _ _ _ hi)
    have hq := PointRate.reciprocal_lip (F := L.realPath (P.anchor x) (S.test x) i)
      (fun u h => (hr _ (P.front_test hm) u h i).1) hl hu'
    have hb : (U.speed i x)⁻¹ = (L.rate (P.anchor x) (S.test x) i (U.place x).re)⁻¹ := by
      unfold speed rate
      rw [ha]
    rw [Real.norm_eq_abs,div_eq_mul_inv,← mul_inv_cancel₀ hp.ne',← mul_sub,abs_mul,abs_of_pos hp]
    have hv : |(U.speed i x)⁻¹ - (P.speed i x)⁻¹| ≤ 4*‖U.place x-P.place x‖ := by
      rw [hb,← hs]
      exact hq.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (U.place x-P.place x)) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hv hp.le).trans_eq (mul_left_comm _ _ _)
  have hh := (tendsto_sub_nhds_zero_iff.mp ht).inv₀ one_ne_zero
  simpa only [inv_one,inv_div] using hh
theorem speed_ratio (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    Tendsto (fun x => U.speed i x/P.speed i x) m (𝓝 1) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · let j := L.child i
      have hj := L.child_lt hi
      have he : Tendsto (P.speed j * δ) m (𝓝 0) := ((S.real_bounds i).smaller hj.le).trans_tendsto hd
      have hl := (T.dep_speed hi).div (S.dep_speed hi) (L.coeff_pos hi).ne'
      rw [div_self (L.coeff_pos hi).ne'] at hl
      have hh := (hl.mul (h.weight_ratio S T he)).mul (ih j hj he)
      simp only [mul_one] at hh
      refine hh.congr' ?_
      filter_upwards [(S.grows i).eventually_gt_atTop 0,(S.grows j).eventually_gt_atTop 0,
        (T.grows j).eventually_gt_atTop 0] with x hi hj hk
      have hp : 0 < P.weight j x := Real.exp_pos _
      have hq : 0 < U.weight j x := Real.exp_pos _
      change U.speed i x / (U.weight j x*U.speed j x) / (P.speed i x / (P.weight j x * P.speed j x)) *
        (U.weight j x/P.weight j x) * (U.speed j x/P.speed j x) = _
      field_simp
    exact h.free_speed S hi hd
end MotionGap
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Speed
section -- module Hilbert16.Flags.Zone.Width
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
variable {J : Set Y} (S : P.Attains bg K) (T : U.Attains bg J)
include S
lemma Attains.width_reserve (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hv : ∀ᶠ x in m,|(P.path i x).im| ≤ Real.pi/2) :
    ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 7/4 := by
  obtain ⟨M,hM⟩ := S.control B
  obtain ⟨R,_,hR⟩ := P.front_estimate M 2 1 (le_refl i)
  filter_upwards [(hR (1/100) (by norm_num)),P.lower,hw,hv,S.rates,S.matchAt,hM,
    (S.grows i).eventually_gt_atTop 0] with x hx hl hw hv hr he hm hp
  have hs : P.place x ∈ L.angularStrip (P.anchor x) (S.test x) i B 2 :=
    ⟨hl,by simp only [hr,le_div_iff₀ hp];exact hw⟩
  have hd := (hx _ hm hs).phase_error
  rw [he.1.path,hr] at hd
  change |(P.path i x).im-(P.place x).im * P.speed i x| ≤ _ at hd
  have ht := abs_sub_abs_le_abs_sub ((P.place x).im * P.speed i x) (P.path i x).im
  rw [abs_sub_comm,abs_mul,abs_of_pos hp] at ht
  linarith [Real.pi_lt_d2]
namespace MotionGap
variable (h : P.MotionGap U δ)
include h T
lemma width (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hv : ∀ᶠ x in m,|(P.path i x).im| ≤ Real.pi/2) (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    ∀ᶠ x in m,|(U.place x).im| * U.speed i x < 2 := by
  have ht := ((isBigO_refl (P.speed i) m).mul h.place.norm_left).trans_tendsto hd
  filter_upwards [S.width_reserve hw hv,(h.speed_ratio S T hd).eventually_le_const (by norm_num : (1:ℝ) < 21/20),
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/16),(S.grows i).eventually_gt_atTop 0] with x hw hr ht hp
  rw [div_le_iff₀ hp] at hr
  change P.speed i x * ‖U.place x - P.place x‖ ≤ 1/16 at ht
  have ha := (abs_sub_abs_le_abs_sub (U.place x).im (P.place x).im).trans (Complex.abs_im_le_norm (U.place x-P.place x))
  linarith [mul_le_mul_of_nonneg_right ha hp.le,mul_le_mul_of_nonneg_left hr (abs_nonneg (U.place x).im)]
lemma core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε)
    (hd : Tendsto (P.speed i * (P.speed i * δ)) m (𝓝 0))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  have hw := hc.mono fun _ hx => hx.1.2.1
  have hv := hc.mono fun _ hx => hx.1.2.2
  have hs : Tendsto (P.speed i * δ) m (𝓝 0) := ((S.forward_bounds hw).constant i).trans_tendsto hd
  have hb := ((isBigO_refl (P.speed i) m).mul (h.path_difference S hw hs le_rfl).norm_left).trans_tendsto hd
  let a := (t+ε)/2
  have ha : t < a := by unfold a; linarith
  have h₁ : 0 < a := ht.trans_lt ha
  have h₂ : 0 < ε-a := by unfold a; linarith
  filter_upwards [U.lower,hc,h.width S T hw hv hs,(S.grows i).eventually_gt_atTop 0,
    hb.eventually_le_const h₂,(h.speed_ratio S T hs).eventually_const_le ((div_lt_one h₁).mpr ha)]
    with x hl hc hw hp hb hr
  have hh : a+(ε-a) ≤ P.speed i x*Real.cos (P.path i x).im := by rw [add_sub_cancel]; exact hc.2
  obtain ⟨hθ,hc⟩ := phase_survives hp h₁.le hc.1.2.2 hh hb
  have hv : 0 ≤ Real.cos (U.path i x).im := by
    exact nonneg_of_mul_nonneg_right (h₁.le.trans hc) hp
  refine ⟨⟨hl,hw.le,hθ⟩,?_⟩
  change t ≤ U.speed i x * Real.cos (U.path i x).im
  calc
    _ = t/a*a := (div_mul_cancel₀ t h₁.ne').symm
    _ ≤ t/a*(P.speed i x*Real.cos (U.path i x).im) := mul_le_mul_of_nonneg_left hc (div_nonneg ht h₁.le)
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hr) hv
end MotionGap
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Width
section -- module Hilbert16.Flags.DepthCost
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)
public def depthTilt := P.speed i x * Real.cos (P.path i x).im
public def rayValue := L.realPath (P.anchor x) (P.background x) i (P.place x).re
lemma depth_height (h : P.speed i x ≠ 0) : height i (P.point x) = P.depthCost i x * P.depthTilt i x := by
  rw [depthCost,depthTilt,← mul_assoc,div_mul_cancel₀ _ h]
  change (Complex.exp _).re = ‖Complex.exp _‖ * _
  rw [Complex.exp_re,Complex.norm_exp]
  rfl
variable {P i x}
lemma double_exp_norm {z t : ℂ} (h : ‖t-z‖ ≤ Real.log 2) : ‖Complex.exp t‖ ≤ 2 * ‖Complex.exp z‖ := by
  have hv := (Complex.re_le_norm (t-z)).trans h
  rw [Complex.sub_re] at hv
  simpa only [Complex.norm_exp,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] using
    Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hv)
lemma shifted_depth {Q : L.TargetFamily m B (Y:=Y)} (h : Tendsto (P.speed i) e atTop)
    (he : Q.speed i =ᶠ[e] P.speed i) (hc : Tendsto (fun x => P.speed i x*‖Q.path i x-P.path i x‖) e (𝓝 0))
    {u : ℝ} (hu : 0 < u) : ∀ᶠ x in e,0 < P.depthCost i x ∧ P.depthCost i x/2 ≤ Q.depthCost i x ∧
      Q.depthCost i x ≤ 2*P.depthCost i x ∧ |Q.depthTilt i x-P.depthTilt i x| ≤ u := by
  filter_upwards [he,h.eventually_ge_atTop 1,hc.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ)<2)),
    hc.eventually_le_const hu] with x he hs hh hc
  have hm := (le_mul_of_one_le_left (norm_nonneg _) hs).trans hh
  have h₁ := double_exp_norm hm
  rw [norm_sub_rev] at hm
  have h₂ := double_exp_norm hm
  have h₀ : 0 < P.speed i x := zero_lt_one.trans_le hs
  simp only [depthCost,depthTilt,he,← mul_sub,abs_mul,abs_of_pos h₀]
  have hpos : 0 < ‖(P.point x).1 i‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  refine ⟨div_pos hpos h₀,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,← mul_div_assoc,div_le_div_iff_of_pos_right h₀]
    exact h₂
  · rw [← mul_div_assoc,div_le_div_iff_of_pos_right h₀]
    exact h₁
  exact (mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (Complex.abs_im_le_norm (Q.path i x-P.path i x))) h₀.le).trans hc
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K)
include S
lemma Attains.ray_grows (i : Fin (n+1)) : Tendsto (P.rayValue i) m atTop := by
  obtain ⟨M,hm⟩ := S.control B
  refine tendsto_atTop.mpr fun C => ?_
  have ha := P.front_packets (((P.front.forward_smooth M).rates i).logRate.grows.eventually_ge_atTop C)
  filter_upwards [ha,hm,P.lower,S.matchAt] with x ha hb hu he
  rw [rayValue,← he.1.ray]
  exact ha _ hb hu
lemma Attains.speed_cap (i : Fin (n+1)) : ∀ᶠ x in m,P.speed i x ≤ P.rayValue i x ^ 2 := by
  obtain ⟨M,hm⟩ := S.control B
  have ha := P.front_packets (((P.front.forward_smooth M).rates i).logRate.upper.bound one_pos)
  filter_upwards [ha,hm,P.lower,S.matchAt,S.rates] with x ha hb hu he hr
  have hh := ha _ hb hu
  change ‖L.rate (P.anchor x) (S.test x) i (P.place x).re‖ ≤ 1*‖L.realPath (P.anchor x) (S.test x) i (P.place x).re ^ 2‖ at hh
  rw [he.1.ray,hr,one_mul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  exact (le_abs_self _).trans hh
variable (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
include hw
lemma Attains.depth_floor : ∀ᶠ x in m,P.weight i x/2 ≤ ‖(P.point x).1 i‖ := by
  obtain ⟨M,hm⟩ := S.control B
  have hs := P.front.forward_smooth M
  have hf := hs.width 2 i
  have ha := P.front_packets (slab_iff.mp (hs.amplitude hf (P.front.forward_controlled hf)))
  filter_upwards [ha,hm,P.lower,S.rates,S.matchAt,hw,(S.grows i).eventually_gt_atTop 0] with x ha hb hu hd he hw hp
  have hv : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (S.test x) i (P.place x).re := by rwa [hd,le_div_iff₀ hp]
  have hh := (ha _ hb hu _ hv).1
  change Real.exp (L.realPath (P.anchor x) (S.test x) i (P.place x).re)/2 ≤
    ‖Complex.exp (L.path (P.anchor x) (S.test x) i (Flags.point (P.place x).re (P.place x).im))‖ at hh
  rw [point_re_im,he.1.path,he.1.ray] at hh
  exact hh
lemma Attains.depth_pays (C : ℝ) (k : ℕ) : ∀ᶠ x in m,C*(P.rayValue i x)^k ≤ P.depthCost i x := by
  let D := |C|+1
  have hD : 0 < D := by unfold D;positivity
  have hg := S.ray_grows i
  have ha := ((Real.isLittleO_pow_exp_atTop (n:=k+2)).comp_tendsto hg).bound (by positivity : 0 < (1/2)/D)
  filter_upwards [hg.eventually_ge_atTop 0,S.speed_cap i,(S.grows i).eventually_gt_atTop 0,S.depth_floor hw,ha] with x hx hb hp hc he
  rw [depthCost,le_div_iff₀ hp]
  change ‖P.rayValue i x ^ (k+2)‖ ≤ 1/2/D*‖P.weight i x‖ at he
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (show 0 ≤ P.weight i x from (Real.exp_pos _).le),pow_add] at he
  calc
    _ ≤ D*P.rayValue i x^k * P.rayValue i x^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) hb hp.le (by positivity)
    _ = D*(P.rayValue i x^k*P.rayValue i x^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hD.le).trans (by rwa [← mul_assoc,mul_div_cancel₀ _ hD.ne',one_div,inv_mul_eq_div])
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.DepthCost
section -- module Hilbert16.Flags.JetCommutator
noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit
variable {α X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {s : α → X → E} {K : α → X × E → E} {N : ℕ}
public def commOp (I : X →L[ℝ] X) (J : E →L[ℝ] E) : (X →L[ℝ] E) →L[ℝ] (X →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ X X E).flip I - (ContinuousLinearMap.compL ℝ X E E) J
namespace JetRoot
variable (h : JetRoot l V N K s x) (I : X →L[ℝ] X) (J : E →L[ℝ] E)
include h
theorem commutator
    (hP : JetLoss l V W N (fun a => comm I J ∘ dp (K a)) ((fun a => (x a,s a (x a)))))
    (hS : JetLoss l V W N (fun a => comm J J ∘ ds (K a)) ((fun a => (x a,s a (x a))))) :
    JetLoss l V W N (fun a => comm I J ∘ fderiv ℝ (s a)) x := by
  have hs := h.bound.lower (Nat.le_succ N)
  have hd := h.bound.diff h.late
  have hp := hP.graph hs h.late
  have hq := hS.graph hs h.late
  have hi := h.inverse_bound.graph hs h.late
  let B := ContinuousLinearMap.compL ℝ X E E
  have ht := ((hp.add (hq.bilin hd h.late B) h.late).bilin hi h.late B.flip).linear h.late
    (-ContinuousLinearMap.id ℝ (X →L[ℝ] E))
  exact ht.congr (h.near.mono fun _ h => h.mono fun _ h => (h.wirtinger I J).symm)
variable {G : α → X × E → E}
theorem defect
    (hG : ∀ᶠ a in l,∀ᶠ z in 𝓝 (((fun a => (x a,s a (x a)))) a),DifferentiableAt ℝ (G a) z ∧
      comm I J (dp (G a) z) = 0 ∧ comm J J (ds (G a) z) = 0)
    (he : JetLoss l V W (N+1) (fun a => K a-G a) ((fun a => (x a,s a (x a))))) :
    JetLoss l V W N (fun a => comm I J ∘ fderiv ℝ (s a)) x := by
  have hf : ∀ᶠ a in l,∀ᶠ z in 𝓝 (((fun a => (x a,s a (x a)))) a),DifferentiableAt ℝ (K a) z :=
    h.field.regular.mono fun _ hh => (hh.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  let T₁ := (commOp I J).comp ((ContinuousLinearMap.compL ℝ X (X × E) E).flip (ContinuousLinearMap.inl ℝ X E))
  let T₂ := (commOp J J).comp ((ContinuousLinearMap.compL ℝ E (X × E) E).flip (ContinuousLinearMap.inr ℝ X E))
  have hd := he.diff
  apply h.commutator I J
  · apply (hd.linear h.late T₁).congr
    filter_upwards [hf,hG] with a hf hg
    filter_upwards [hf,hg] with z hf hg
    change T₁ (fderiv ℝ (K a - G a) z) = T₁ (fderiv ℝ (K a) z)
    rw [fderiv_sub hf hg.1,map_sub,sub_eq_self]
    exact hg.2.1
  apply (hd.linear h.late T₂).congr
  filter_upwards [hf,hG] with a hf hg
  filter_upwards [hf,hg] with z hf hg
  change T₂ (fderiv ℝ (K a - G a) z) = T₂ (fderiv ℝ (K a) z)
  rw [fderiv_sub hf hg.1,map_sub,sub_eq_self]
  exact hg.2.2
end JetRoot
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.JetCommutator
section -- module Hilbert16.Flags.ScalarJetRoot
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.JetRoot
open Implicit CauchyGreen
variable {α : Type} {l : Filter α} {V W : α → ℝ} {x : α → ℂ}
  {s : α → ℂ → ℂ} {K G : α → ℂ × ℂ → ℂ} {N : ℕ}
lemma hol_comm {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : DifferentiableAt ℂ f z) :
    comm (ContinuousLinearMap.mul ℝ ℂ Complex.I) (ContinuousLinearMap.mul ℝ ℂ Complex.I) (dp f z) = 0 ∧ comm (ContinuousLinearMap.mul ℝ ℂ Complex.I) (ContinuousLinearMap.mul ℝ ℂ Complex.I) (ds f z) = 0 := by
  have h (w : ℂ × ℂ) : fderiv ℝ f z (I • w) = I * fderiv ℝ f z w := by
    rw [hf.fderiv_restrictScalars ℝ];exact map_smul (fderiv ℂ f z) _ _
  constructor
  · ext v
    change fderiv ℝ f z (I*v,0) - I*fderiv ℝ f z (v,0) = 0
    rw [sub_eq_zero]
    simpa using h (v,0)
  ext v
  change fderiv ℝ f z (0,I*v) - I*fderiv ℝ f z (0,v) = 0
  rw [sub_eq_zero]
  simpa using h (0,v)
theorem scalar (h : JetRoot l V N K s x)
    (hg : ∀ᶠ a in l,AnalyticAt ℂ (G a) (x a,s a (x a)))
    (he : JetLoss l V W (N+1) (fun a => K a-G a) (fun a => (x a,s a (x a)))) :
    JetLoss l V W N (fun a => dbar (s a)) x := by
  have ha := h.defect (ContinuousLinearMap.mul ℝ ℂ Complex.I) (ContinuousLinearMap.mul ℝ ℂ Complex.I) (hg.mono fun _ h => h.eventually_analyticAt.mono fun _ h =>
    ⟨h.differentiableAt.restrictScalars ℝ,hol_comm h.differentiableAt⟩) he
  let A := (-2*I)⁻¹ • ContinuousLinearMap.apply ℝ ℂ (1:ℂ)
  apply (ha.linear h.late A).congr
  refine .of_forall fun a => .of_forall fun z => ?_
  change (-2*I)⁻¹ * comm (ContinuousLinearMap.mul ℝ ℂ Complex.I) (ContinuousLinearMap.mul ℝ ℂ Complex.I) (fderiv ℝ (s a) z) 1 = dbar (s a) z
  have hh := comm_one (s a) z
  dsimp only at hh
  rw [hh,← mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) I_ne_zero),one_mul]
end Hilbert16.Flags.JetRoot
end
end -- module Hilbert16.Flags.ScalarJetRoot
section -- module Hilbert16.Flags.FrozenImplicit
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {z : β → Point n Y} {i : Fin (n+1)} {t : β → ℂ}
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}
namespace FreezeSite
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {q : β → E → Point n Y} {x : β → E}
omit [CompleteSpace Y] [IsScalarTower ℝ ℂ E] in
theorem chart (h : L.FreezeSite m bg i F S ((fun a => q a (x a))) t N) (hb : ∀ᶠ a in m,∀ᶠ w in 𝓝 (x a),L.Balanced bg (q a w))
    (he : ExpJets m (overhead i ((fun a => q a (x a))) t) N (fun a => lowerPoint i ∘ q a) x)
    (ha : ∀ᶠ a in m,AnalyticAt ℂ (lowerPoint i ∘ q a) (x a)) :
    ExpJets m (overhead i ((fun a => q a (x a))) t) N (fun a => F ∘ q a) x ∧ ∃ G : β → E → ℂ,
      (∀ᶠ a in m,AnalyticAt ℂ (G a) (x a)) ∧ JetLoss m (overhead i ((fun a => q a (x a))) t) (frozenLoss i S N ((fun a => q a (x a)))) N (fun a => F ∘ q a - G a) x := by
  obtain ⟨r,_,C,hf⟩ := h.samples
  have hr : ∀ᶠ a in m,S.live ∘ lowerPoint i ∘ q a =ᶠ[𝓝 (x a)] F ∘ q a := by
    filter_upwards [hf,ha,hb] with a hf ha hb
    exact (hf.read ha.continuousAt hb).symm
  have hd := h.live.comp (x:=x) (f:=fun a => lowerPoint i ∘ q a) he h.late
  let G := fun a => S.frozen (((fun a => q a (x a))) a) ∘ lowerPoint i ∘ q a
  refine ⟨hd.congr hr,G,(hf.and ha).mono (fun _ h => h.1.hol.comp_of_eq h.2 rfl),?_⟩
  have hs := h.loss.comp (x:=x) (f:=fun a => lowerPoint i ∘ q a) he h.late
  exact hs.congr (hr.mono fun _ h => h.sub .rfl)
end FreezeSite
namespace FreezeSite
variable {q : β → ℂ × ℂ → Point n Y} {a : β → ℂ} {s : β → ℂ → ℂ}
omit [CompleteSpace Y] in
theorem implicit (h : L.FreezeSite m bg i F S ((fun x => q x (((fun x => (a x,s x (a x)))) x))) a (N+1)) (hb : ∀ᶠ x in m,∀ᶠ w in 𝓝 (((fun x => (a x,s x (a x)))) x),L.Balanced bg (q x w))
    (he : ExpJets m (overhead i ((fun x => q x (((fun x => (a x,s x (a x)))) x))) a) (N+1) (fun x => lowerPoint i ∘ q x) ((fun x => (a x,s x (a x)))))
    (ha : ∀ᶠ x in m,AnalyticAt ℂ (lowerPoint i ∘ q x) (((fun x => (a x,s x (a x)))) x))
    (hz : ∀ᶠ x in m,∀ᶠ w in 𝓝 (a x), ((fun x => F ∘ q x)) x (w,s x w) = 0)
    (hs : ∀ᶠ x in m,ContDiffAt ℝ (N+1:ℕ) (s x) (a x))
    (hu : ExpBound m (overhead i ((fun x => q x (((fun x => (a x,s x (a x)))) x))) a) (fun x => s x (a x)))
    (hc : ∃ d : (ℂ →L[ℝ] ℂ)ˣ,Tendsto (fun x => ds (((fun x => F ∘ q x)) x) (((fun x => (a x,s x (a x)))) x)) m (𝓝 (d:ℂ →L[ℝ] ℂ))) :
    ExpJets m (overhead i ((fun x => q x (((fun x => (a x,s x (a x)))) x))) a) (N+1) s a ∧ JetLoss m (overhead i ((fun x => q x (((fun x => (a x,s x (a x)))) x))) a) (frozenLoss i S (N+1) ((fun x => q x (((fun x => (a x,s x (a x)))) x)))) N (fun x => dbar (s x)) a ∧
    ∃ r > 0,∀ᶠ x in m,L.JetDamped i (((fun x => q x (((fun x => (a x,s x (a x)))) x))) x) r (∑ k ∈ Finset.range (N+1),‖iteratedFDeriv ℝ k (dbar (s x)) (a x)‖) := by
  obtain ⟨hF,G,hG,hd⟩ := h.chart (x:=((fun x => (a x,s x (a x))))) hb he ha
  have hr : JetRoot m (overhead i ((fun x => q x (((fun x => (a x,s x (a x)))) x))) a) N ((fun x => F ∘ q x)) s a := ⟨h.late,hz,hs,hF,hu,hc⟩
  have hv := hr.scalar hG hd
  refine ⟨hr.bound,hv,h.absorb (.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_⟩
  obtain ⟨C,hC⟩ := hv.size
  refine ⟨1+C,?_⟩
  filter_upwards [hC,(Real.tendsto_exp_atTop.comp h.late).eventually_ge_atTop ((N+1:ℕ):ℝ),hv.nonneg]
    with x hc he hw
  rw [add_mul,one_mul,Real.exp_add,mul_assoc]
  calc
    _ ≤ ∑ _ ∈ Finset.range (N+1),Real.exp (C*(overhead i ((fun x => q x (((fun x => (a x,s x (a x)))) x))) a) x)*(frozenLoss i S (N+1) ((fun x => q x (((fun x => (a x,s x (a x)))) x)))) x :=
      Finset.sum_le_sum (fun k hk => hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right he (by positivity)
end FreezeSite
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.FrozenImplicit
section -- module Hilbert16.Flags.IntermediateSolve
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
variable {w : ι → ℝ} {U V : Tree n (ι → ℂ) (n+1)} {c : ℂ}
  (hu : L.RowPivot y bg w U V c A) (hf : L.RowFreezes bg y A i (U.centerRow i) S)
  (hd : p ≤ (d:ℝ)) (hi : i < Fin.last n)
variable (hfar : Tendsto P.anchor m l)
include hu hf hd hi hfar
theorem TargetJets.row_secant : ∀ᶠ δ in 𝓝[>] (0:ℝ),discs.Secant (P.part A p i δ) (P.discSize (d+3)) ((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) c := by
  let R := fun x => 3*(P.discSize (d+3)) x
  have hr : ∀ᶠ x in m,R x ≤ 3*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h];exact le_rfl
  have hz : Tendsto (P.discSize (d+3)) m (𝓝 0) := by
    have hz := ((ht.height.congr' (h.place.mono fun _ h => congrArg im h)).abs).pow (d+3)
    rw [abs_zero,zero_pow (by omega : d+3 ≠ 0)] at hz;exact hz
  have he : Tendsto Prod.snd (discs m R) (𝓝 0) := by
    refine squeeze_zero_norm' discs.width ?_
    simpa only [mul_zero,comp_def,R] using (hz.const_mul 3).comp (show Tendsto Prod.fst (discs m R) m from discs.base)
  have hx := (h.sweep (lift w) hr).trial_chart (ht.sweep _ hr) hg hs hM hA (hp.trans (lt_add_one p).le)
      hf (lift w) (z:=P.point ∘ Prod.fst) (t:=Prod.snd) (h.sweep_point (lift w) hr) he
  obtain ⟨ε,hε,k,hk,hrg,htd⟩ := ((TestPath.small_parameters one_pos).and hx).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1),h.linearizes ht hg hs hu hp hd i hr hfar] with δ hδ hv
  have hl : δ < ε := hδ.2.trans_lt (half_lt_self hε.1)
  have he := h.part_discs (i:=i) ht hg hs (lift w) hr hu.outer.pos hp (lt_add_one p) hd hδ.1.le hl
  refine ⟨?_,(hrg.mono fun _ h => h.1).filter_mono he,htd.mono_left he,?_⟩
  · filter_upwards [h.active_height ht hg hs hM hA hp ⟨hδ.1,hl.le.trans hε.2⟩ hi,
      (hz.eventually_le_const one_pos).filter_mono part_le] with x hh hx
    exact ⟨pow_pos (abs_pos.mpr hh) _,hx⟩
  refine hv.congr' ?_ .rfl
  filter_upwards [discs.base.eventually (h.reach.filter_mono part_le)] with x hx
  simp only [trialField,trialSweep,hx.point,L.joint_trial,zero_smul,add_zero]
theorem TargetJets.solve_row {D : ℕ} {a : ℝ} {Q' : β → Gaussian.Request ι D}
    (hj : P.TargetJets bg Q') (ht₀ : Gaussian.Request.Receding Q' y a m) (hm : P.Vanishes Q' y bg U.root (d+3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (fun x => nearestZero (((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) x)) =o[P.part A p i δ] (P.discSize (d+3)) ∧
      ∀ᶠ x in P.part A p i δ, ‖nearestZero (((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) x)‖ < (P.discSize (d+3)) x ∧ ((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) x (nearestZero (((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) x)) = 0 ∧
        ∀ t,‖t‖ ≤ (P.discSize (d+3)) x → ((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) x t = 0 → t = nearestZero (((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) x) := by
  filter_upwards [h.row_secant ht hg hs hM hA hp hu hf hd hi hfar,
    TestedSpans.residual hu.row hu.value.analytic_center hj ht₀ hp i hu.base] with δ hr he
  refine hr.solve hu.outer.profile.unit ((he (d+3)).congr' ?_ .rfl)
  filter_upwards [h.reach.filter_mono part_le,hm.filter_mono part_le] with x hx hm
  simp only [trialField,hx.point,L.joint_trial,zero_smul,add_zero]
  refine sub_eq_self.mpr ?_
  unfold DiscEstimate.poly
  exact Finset.sum_eq_zero fun k hk => by rw [hm k (Finset.mem_range.mp hk),zero_div,mul_zero]
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.IntermediateSolve
section -- module Hilbert16.Flags.PartialTrials
noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  {i : Fin (n+1)} {u v : Point n Y} {bg : Fin (n+1) → Y → ℂ}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  {w : Y} {F : Point n Y → ℂ} {S : RowFormula n Y} {r C R : ℝ} {t : ℂ}
variable {L} [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {x : E} (b : E → Point n Y) (a : E → ℂ)
omit [CompleteSpace E] in
lemma FrozenAt.along (hf : L.FrozenAt bg i F S N r C ((L.trialPoint bg w) (b x) (a x)))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) ((L.trialPoint bg w) (b x) (a x)).2)
    (hz : ContDiffAt ℝ N (lowerPoint i ∘ b) x) (hs : ContDiffAt ℝ N a x) :
    ContDiffAt ℝ N (fun z => (L.trialField bg w F) (b z) (a z)) x := by
  have he : (fun z => lowerPoint i ((L.trialPoint bg w) (b z) (a z))) = fun z => lowerPoint i ((L.trialPoint bg w) (lowerPoint i (b z)) (a z)) := by
    funext z
    exact L.mask_trial (u:=b z) (v:=lowerPoint i (b z)) (bg:=bg) (w:=w) (lowerPoint_eq (fun j hj => by simp [lowerPoint,hj]) rfl) (a z)
  have hd : AnalyticAt ℂ (lowerPoint i ∘ L.shiftedInput bg w) (lowerPoint i (b x),a x) :=
    (lowerPoint_analytic i _).comp (shiftedInput_analytic (p:=(lowerPoint i (b x),a x)) hg)
  have h : ContDiffAt ℝ N (lowerPoint i ∘ (fun z => (L.trialPoint bg w) (b z) (a z))) x := by
    change ContDiffAt ℝ N (fun z => lowerPoint i ((L.trialPoint bg w) (b z) (a z))) x
    rw [he]; exact (hd.restrictScalars.contDiffAt (n:=N)).comp x (hz.prodMk hs)
  exact hf.regular (q:=fun z => (L.trialPoint bg w) (b z) (a z)) h (.of_forall fun _ => L.rebuild_balanced bg _)
lemma nearest_along (hN : 0 < N) {c : ℂ}
    (hs : ‖(L.nearest bg w F) (b x)‖ < R) (hz : (L.trialField bg w F) (b x) ((L.nearest bg w F) (b x)) = 0)
    (ht : Implicit.Trial ((L.trialField bg w F) (b x)) (DiscEstimate.gradient c⁻¹) (1/2) (closedBall 0 R))
    (hf : ∀ t,‖t‖ ≤ R → ∃ r C,L.FrozenAt bg i F S N r C ((L.trialPoint bg w) (b x) t))
    (hg : ∀ t,‖t‖ ≤ R → ∀ j,L.dep j → AnalyticAt ℂ (bg j) ((L.trialPoint bg w) (b x) t).2)
    (he : ContDiffAt ℝ N (lowerPoint i ∘ b) x) :
    ContDiffAt ℝ N ((L.nearest bg w F) ∘ b) x ∧ ∀ᶠ z in 𝓝 x,(L.trialField bg w F) (b z) ((L.nearest bg w F) (b z)) = 0 := by
  let K := fun z : E × ℂ => (L.trialField bg w F) (b z.1) z.2
  have hu (t : ℂ) (ht' : ‖t‖ ≤ R) (h₀ : K (x,t) = 0) : t = (L.nearest bg w F) (b x) :=
    ht.injOn (mem_closedBall_zero_iff.mpr ht') (mem_closedBall_zero_iff.mpr hs.le) (h₀.trans hz.symm)
  have hh (t : ℂ) (ht : ‖t‖ ≤ R) : ContDiffAt ℝ N K (x,t) := by
    obtain ⟨_,_,h⟩ := hf t ht
    have h₁ : ContDiffAt ℝ N ((lowerPoint i ∘ b) ∘ Prod.fst) (x,t) := he.comp (x,t) contDiffAt_fst
    exact h.along (b ∘ Prod.fst) Prod.snd (x:=(x,t)) (hg t ht)
      h₁ contDiffAt_snd
  obtain ⟨e,he,_⟩ := ht.inverse (mem_closedBall_zero_iff.mpr hs.le)
  exact nearestZero.smooth (K:=K) hN hs hz hu (hh _ hs.le) (fun t ht => (hh t ht).continuousAt) ⟨e,he⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PartialTrials
section -- module Hilbert16.Flags.SmoothIntermediate
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
public structure RowDisc (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ)
    (i : Fin (n+1)) (F : Point n (ι → ℂ) → ℂ) (S : RowFormula n (ι → ℂ)) (c : ℂ)
    (u : Point n (ι → ℂ)) (R : ℝ) (N : ℕ) : Prop where
  inside : ‖L.nearest bg w F u‖ < R
  zero : L.trialField bg w F u (L.nearest bg w F u) = 0
  trial : Implicit.Trial (L.trialField bg w F u) (DiscEstimate.gradient c⁻¹) (1/2) (Metric.closedBall 0 R)
  regular : ∀ t,‖t‖ ≤ R → ∃ r C,L.FrozenAt bg i F S N r C (L.trialPoint bg w u t)
  analytic : ∀ t,‖t‖ ≤ R → ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.trialPoint bg w u t).2
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
variable {w : ι → ℝ} {U V : Tree n (ι → ℂ) (n+1)} {c : ℂ}
  (hu : L.RowPivot y bg w U V c A) (hf : L.RowFreezes bg y A i (U.centerRow i) S)
  (hd : p ≤ (d:ℝ)) (hi : i < Fin.last n)
variable (hfar : Tendsto P.anchor m l)
include hu hf hd hi hfar
theorem TargetJets.row_disc {D : ℕ} {a : ℝ} {Q' : β → Gaussian.Request ι D}
    (hj : P.TargetJets bg Q') (ht₀ : Gaussian.Request.Receding Q' y a m) (hm : P.Vanishes Q' y bg U.root (d+3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ᶠ x in P.part A p i δ,
      L.RowDisc bg (lift w) i (U.centerRow i) S c ((P.point) x) ((P.discSize (d+3)) x) N := by
  have hr : ∀ᶠ x in m,(P.discSize (d+3)) x ≤ 1*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h,one_mul];exact le_rfl
  let X := P.sweep bg (lift w) (P.discSize (d+3))
  have hX := h.sweep (lift w) hr
  have ht' := ht.sweep (lift w) hr
  have hx := hf X hX ht' (hp.trans (lt_add_one p).le)
  have he := ArcCenters.near_background hg (ht'.target_limit.congr' hX.target)
  obtain ⟨ε,hε,hf'⟩ := ((TestPath.small_parameters one_pos).and hx).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1),
    h.row_secant ht hg hs hM hA hp hu hf hd hi hfar,h.solve_row ht hg hs hM hA hp hu hf hd hi hfar hj ht₀ hm] with δ hδ hh hl N
  obtain ⟨a,_,b,hf'⟩ := hf' N
  have hs' := h.part_discs (i:=i) ht hg hs (lift w) hr hu.outer.pos hp (lt_add_one p) hd
    hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have hj : ∀ᶠ x in discs (P.part A p i δ) (P.discSize (d+3)),
      (∃ a b,L.FrozenAt bg i (U.centerRow i) S N a b (L.shiftedInput bg (lift w) ((P.point) x.1,x.2))) ∧
      ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.shiftedInput bg (lift w) ((P.point) x.1,x.2)).2 := by
    filter_upwards [hf'.filter_mono hs',(h.sweep_point (lift w) hr).filter_mono (discs.mono_base part_le),
      he.filter_mono (discs.mono_base part_le)] with x hf hx hg
    change X.point x = L.shiftedInput bg (lift w) ((P.point) x.1,x.2) at hx
    rw [← hx];exact ⟨⟨_,_,hf⟩,hg⟩
  filter_upwards [hh.trial hu.outer.profile.unit,hl.2,discs.every.mp hj] with x ht hs hg
  exact ⟨hs.1,hs.2.1,ht,fun t ht => (hg t ht).1,fun t ht => (hg t ht).2⟩
theorem TargetJets.smooth_row {D : ℕ} {a : ℝ} {Q' : β → Gaussian.Request ι D}
    (hj : P.TargetJets bg Q') (ht₀ : Gaussian.Request.Receding Q' y a m) (hm : P.Vanishes Q' y bg U.root (d+3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,0 < N → ∀ᶠ x in P.part A p i δ,
      ContDiffAt ℝ N (L.nearest bg (lift w) (U.centerRow i)) ((P.point) x) ∧ (∀ᶠ z in 𝓝 ((P.point) x),(L.displacedField bg (lift w) (U.centerRow i)) (z,(L.nearest bg (lift w) (U.centerRow i)) z) = 0) ∧
        ∃ e : ℂ ≃L[ℝ] ℂ,(e : ℂ →L[ℝ] ℂ) = fderiv ℝ (((fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))) x) ((L.nearest bg (lift w) (U.centerRow i)) ((P.point) x)) ∧
          ‖(e.symm : ℂ →L[ℝ] ℂ)‖ ≤ 2*‖DiscEstimate.gradient c⁻¹‖ := by
  filter_upwards [h.row_disc ht hg hs hM hA hp hu hf hd hi hfar hj ht₀ hm] with δ hh N hN
  filter_upwards [hh N] with x hx
  refine nearest_smooth hN hx.inside hx.zero hx.trial (fun t ht => ?_)
  obtain ⟨_,_,hf⟩ := hx.regular t ht
  exact hf.perturbed (p:=((P.point) x,t)) (hx.analytic t ht)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.SmoothIntermediate
section -- module Hilbert16.Flags.TrialExposure
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags
variable {β γ X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {m : Filter β} {l : Filter γ} {b : γ → β} {V : β → ℝ} {W : γ → ℝ} {x : β → X} {N : ℕ}
lemma ExpJets.select {f : β → X → E} (h : ExpJets m V N f x) (hb : Tendsto b l m)
    (hw : V ∘ b =ᶠ[l] W) : ExpJets l W N (f ∘ b) (x ∘ b) := by
  refine ⟨hb.eventually h.regular,fun k hk => ?_⟩
  obtain ⟨C,h⟩ := h.size k hk
  exact ⟨C,((hb.eventually h).and hw).mono fun _ h => by rw [← h.2];exact h.1⟩
namespace Layout
open Transfer
variable {α ι : Type} [Fintype ι] {u : Filter α} {f : Frame α} {n : ℕ}
public structure Exposure (L : Layout f u n) (m : Filter β) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℂ)
    (i : Fin (n+1)) (F : Point n (ι → ℂ) → ℂ) (S : RowFormula n (ι → ℂ))
    (a : β → α) (t : β → ℂ) (z : β → Point n (ι → ℂ)) (N : ℕ) : Prop where
  site : L.FreezeSite m bg i F S z t N
  ordinary : Tendsto (fun x => (z x).2) m (𝓝 y)
  free : ∀ᶠ x in m,∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path (a x) (fun _ _ => 0) j) (t x)
  scale : ∀ j ≤ i,ExpBound m (overhead i z t) (fun x => (z x).1 j)
  jets : ∀ j ≤ i,¬L.dep j → ExpJets m (overhead i z t) N
    (fun x => Complex.exp ∘ L.path (a x) (fun _ _ => 0) j) t
variable {L : Layout f u n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℂ}
    {i : Fin (n+1)} {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
    {a : β → α} {t : β → ℂ} {z : β → Point n (ι → ℂ)} {w : γ → Point n (ι → ℂ)}
lemma Exposure.select (h : L.Exposure m bg y i F S a t z N) (hb : Tendsto b l m)
    (he : z ∘ b =ᶠ[l] w) : L.Exposure l bg y i F S (a ∘ b) (t ∘ b) w N := by
  have ht : (overhead i z t) ∘ b =ᶠ[l] overhead i w (t ∘ b) := by
    filter_upwards [he] with x hx
    simp only [comp_apply,overhead,← hx]
  have hv := (h.site.large.comp hb).congr' (he.fun_comp (expense i))
  refine ⟨⟨hv,?_,?_⟩,(h.ordinary.comp hb).congr' (he.fun_comp Prod.snd),hb.eventually h.free,?_,
    fun j hj hf => (h.jets j hj hf).select hb ht⟩
  · intro r hr K
    filter_upwards [hb.eventually (h.site.costs r hr K),he] with x hx he
    rw [← he];exact hx
  · obtain ⟨r,hr,K,hf⟩ := h.site.samples
    refine ⟨r,hr,K,?_⟩
    filter_upwards [hb.eventually hf,he] with x hx he
    rw [← he];exact hx
  intro j hj
  obtain ⟨C,hc⟩ := h.scale j hj
  refine ⟨C,?_⟩
  filter_upwards [hb.eventually hc,he,ht] with x hx he ht
  rw [← ht,← he];exact hx
end Layout
end Hilbert16.Flags
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
theorem TargetJets.exposure (hf : L.RowFreezes bg y A i F S) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,L.Exposure (P.part A p i δ) bg (lift y) i F S P.anchor P.place P.point N := by
  filter_upwards [TestPath.small_parameters one_pos,hf P h ht hp] with δ hd hf N
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp hd i
  have h₀ : 0 < A := by linarith [hM.large]
  refine ⟨⟨tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hu,
      fun _ hr K => h.priced_cost ht hg hs hM hA hp hd hr i K,hf N⟩,
    (ht.target_limit.congr' h.target).mono_left part_le,h.active_free ht hg hs hM hA hp hd,?_,
    fun _ hj hf => h.active_scales ht hg hs hM hA hp hd hj hf N⟩
  intro j hj
  refine ⟨1+1/A,(hv j hj).mono fun x hx => hx.trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (costHeight_nonneg i (P.place x))) (by positivity)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.TrialExposure
section -- module Hilbert16.Flags.SelectedExposure
noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp
variable (w : ι → ℂ) (hf : L.RowFreezes bg y A i F S)
    (hd : p ≤ (d:ℝ)) (s : β → ℂ)
include hf hd
theorem TargetJets.select_exposed (hr : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in P.part A p i δ,‖s x‖ ≤ (P.discSize (d+3)) x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,L.Exposure (P.part A p i δ) bg (lift y) i F S P.anchor P.place (fun x => L.trialPoint bg w (P.point x) (s x)) N := by
  have he : ∀ᶠ x in m,(P.discSize (d+3)) x ≤ 1*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h,one_mul];exact le_rfl
  have hX := h.sweep w he
  have hh := hX.exposure (ht.sweep w he) hg hs hM hA (hp.trans (lt_add_one p).le) hf
  obtain ⟨ε,hε,hh⟩ := ((TestPath.small_parameters one_pos).and hh).exists
  filter_upwards [hr,TestPath.small_parameters (half_pos hε.1)] with δ hr hδ N
  have hu := h.part_discs (i:=i) (A:=A) ht hg hs w he (by linarith [hM.large]) hp (lt_add_one p) hd
    hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have hx := (discs.select hr).mono_right hu
  have hy := (hx.mono_right part_le).eventually (h.sweep_point w he)
  exact (hh N).select hx hy
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.SelectedExposure
section -- module Hilbert16.Flags.ExposedChart
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ)
  {y : ι → ℂ} {i : Fin (n+1)} {F : Point n (ι → ℂ) → ℂ}
  {S : RowFormula n (ι → ℂ)} {a : β → α} {t b : β → ℂ} {φ : β → ℂ → ι → ℂ}
public def aroundPoint (a : α) (φ : ℂ → ι → ℂ) (p : ℂ × ℂ) :=
  L.jointPoint bg a (p.1,φ p.1+p.2 • w)
variable {L bg w}
namespace Exposure
theorem joint (h : L.Exposure m bg y i F S a t ((fun x => ((fun x => L.aroundPoint bg w (a x) (φ x))) x (((fun x => (t x,b x))) x))) N)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y) (hb : Tendsto b m (𝓝 0))
    (ha : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (t x)) (hφ : ExpJets m (overhead i ((fun x => ((fun x => L.aroundPoint bg w (a x) (φ x))) x (((fun x => (t x,b x))) x))) t) N φ t) :
    ExpJets m (overhead i ((fun x => ((fun x => L.aroundPoint bg w (a x) (φ x))) x (((fun x => (t x,b x))) x))) t) N (fun x => lowerPoint i ∘ ((fun x => L.aroundPoint bg w (a x) (φ x))) x) ((fun x => (t x,b x))) ∧
      ∀ᶠ x in m,AnalyticAt ℂ (lowerPoint i ∘ ((fun x => L.aroundPoint bg w (a x) (φ x))) x) (((fun x => (t x,b x))) x) := by
  have hx : ∀ᶠ p in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) p := by
    apply eventually_all.mpr;intro j
    by_cases hj : L.dep j
    · exact (hg j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  have hv := h.site.late
  constructor
  · let L₁ := ContinuousLinearMap.fst ℝ ℂ ℂ
    let L₂ := ContinuousLinearMap.snd ℝ ℂ ℂ
    have hw : AnalyticAt ℂ (fun z : ℂ => z • w) 0 := analyticAt_id.smul analyticAt_const
    have he := ExpJets.at_limit hv hb (hw.restrictScalars.contDiffAt (n:=N))
    have hs : ExpJets m (overhead i ((fun x => ((fun x => L.aroundPoint bg w (a x) (φ x))) x (((fun x => (t x,b x))) x))) t) N (fun x z => (((fun x => L.aroundPoint bg w (a x) (φ x))) x z).2) ((fun x => (t x,b x))) :=
      (ExpJets.right_linear (x:=((fun x => (t x,b x)))) L₁ hφ hv).add (ExpJets.right_linear (x:=((fun x => (t x,b x)))) L₂ he hv) hv
    refine L.balanced_jets (q:=fun x => L.aroundPoint bg w (a x) (φ x)) (x:=((fun x => (t x,b x)))) hv
      (.of_forall fun x => .of_forall fun _ => L.joint_balanced bg _ _) h.ordinary
      (fun j hj => (hg j hj).restrictScalars.contDiffAt) hs h.scale ?_
    intro j hj hf
    have he := ExpJets.right_linear (x:=((fun x => (t x,b x)))) L₁ (h.jets j hj hf) hv
    apply he.congr
    refine .of_forall fun x => .of_forall fun u => ?_
    simp only [aroundPoint,jointPoint,L.jointPath_free hf (fun _ _ => 0),comp_apply]
    rfl
  filter_upwards [h.ordinary.eventually hx,h.free,ha] with x hx hf ha
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,φ x p.1+p.2 • w)) (((fun x => (t x,b x))) x) :=
    analyticAt_fst.prod ((ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  exact (L.joint_lower bg hx hf).comp_of_eq h₁ rfl
end Exposure
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.ExposedChart
section -- module Hilbert16.Flags.LevelSolution
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
public def input (x : β) (z : ℂ) : Point n (ι → ℂ) := L.jointPoint bg (P.a x) (z,φ x z)
omit [Fintype ι] in
lemma scene_input (v : β → ℝ) (x : β) : (P.scene bg φ v).point x = P.input bg φ x (P.atHeight v x) :=
  Prod.ext (funext fun _ => congrArg Complex.exp (L.jointPath_at (fun _ _ => rfl) _).symm) rfl
public def adjustment (x : β) (z : ℂ) := L.nearest bg (lift w) (U.centerRow i)
  (P.input bg (P.provision bg w U.root φ d) x z)
public def layer (x : β) := prolong (P.provision bg w U.root φ d x) (lift w) (P.adjustment bg w φ U i d x)
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hj : i < Fin.last n)
  (hf : L.RowFreezes bg y A i (U.centerRow i) S)
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf
theorem Data.layer_disc :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), (fun x => (P.adjustment bg w φ U i (d+2)) x ((P.atHeight v) x)) =o[((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p i δ] (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) ∧
      ∀ N,∀ᶠ x in ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p i δ,L.RowDisc bg (lift w) i (U.centerRow i) S c ((P.input bg (P.provision bg w U.root φ (d+2))) x ((P.atHeight v) x)) ((TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x) N := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  let hp' := hp.outer.profile
  obtain ⟨g,h⟩ := ha.branch hg hs hp' hi
  let R := Corrects.proxy hg hs hp' ha h
  obtain ⟨C,ht⟩ := Corrects.entry hg hs hp' ha h hb hv (d+2)
  have hX := Corrects.provision_jets hg hs hp' ha h v (d+2) (by omega)
  have hY := (hX.drop (by omega)).drop hd'
  have hr := R.recedes hg hs hp' hv (R.predicts ht)
  have hm : ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).Vanishes (R.request v (R.pose v (P.observed (translate φ w (P.move bg w U.root)) v) (d+2)) (d+2))
    y bg U.root (d+3) := R.vanishes hg hs hp'
  filter_upwards [hY.solve_row hr.drop.drop hg hs hM hA h₂ hp hf hd hj P.far hX hr hm,
    hY.row_disc hr.drop.drop hg hs hM hA h₂ hp hf hd hj P.far hX hr hm] with δ hh ht
  simp only [scene_input] at hh ht
  exact ⟨hh.1,ht⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LevelSolution
section -- module Hilbert16.Flags.LevelRegularity
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.BandRoot
variable {H : ℂ × ℂ → ℂ} {g : ℂ → ℂ} {u : ℝ} {z : ℂ}
lemma Germ.smooth_seed (h : Germ H g u) (hu : z.re = u) (d N : ℕ) : ContDiffAt ℝ N (seed H d) z := by
  subst u
  have hr : ContDiffAt ℝ N Complex.re z := reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ N Complex.im z := imCLM.contDiff.contDiffAt
  refine ((h.regular.contDiffAt (n:=N)).comp z hr).add (ContDiffAt.sum fun j _ => ?_)
  have he := ((h.jet_regular (j.val+1)).contDiffAt (n:=N)).comp z hr
  exact ((hi.pow _).div_const _).smul (contDiffAt_const.mul he)
end Hilbert16.Flags.BandRoot
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hj : i < Fin.last n)
  (hf : L.RowFreezes bg y A i (U.centerRow i) S)
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf
theorem Data.layer_smooth :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,0 < N → ∀ᶠ x in ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p i δ,
      ContDiffAt ℝ N ((P.adjustment bg w φ U i (d+2)) x) ((P.atHeight v) x) ∧ ContDiffAt ℝ N ((P.layer bg w φ U i (d+2)) x) ((P.atHeight v) x) ∧
      ∀ᶠ t in 𝓝 ((P.atHeight v) x), U.centerRow i (P.input bg (P.layer bg w φ U i (d+2)) x t) = 0 := by
  let hp' := hp.outer.profile
  obtain ⟨g,h⟩ := ha.branch hg hs hp' hi
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp' hi hb hv (d+2) (by omega)
  have he := near_background hg (hr.target_limit.congr' hQ.target)
  filter_upwards [TestPath.small_parameters one_pos,ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd hj hf] with δ hδ hs' N hN
  have ht := hQ.active_free (i:=i) hr hg hs hM hA h₂ hδ
  filter_upwards [hs'.2 N,ht,he.filter_mono TargetFamily.part_le,
    (Corrects.agrees hg hs hp' ha h).filter_mono TargetFamily.part_le,
    (hb.regular hv).filter_mono TargetFamily.part_le] with x hx ht he hs hr
  have h₁ : ContDiffAt ℝ N ((P.provision bg w U.root φ (d+2)) x) ((P.atHeight v) x) :=
    hr.restrictScalars.contDiffAt.add ((hs.smooth_seed (point_re _ _) (d+2) N).smul contDiffAt_const)
  have h₂ : ContDiffAt ℝ N (lowerPoint i ∘ (P.input bg (P.provision bg w U.root φ (d+2))) x) ((P.atHeight v) x) := by
    have hj' := L.joint_lower bg he ht
    change ContDiffAt ℝ N ((lowerPoint i ∘ L.jointPoint bg (P.a x)) ∘ fun t => (t,(P.provision bg w U.root φ (d+2)) x t)) ((P.atHeight v) x)
    exact (hj'.restrictScalars.contDiffAt (n:=N)).comp ((P.atHeight v) x) (contDiffAt_id.prodMk h₁)
  obtain ⟨h₃,h₄⟩ := nearest_along ((P.input bg (P.provision bg w U.root φ (d+2))) x) hN hx.inside hx.zero hx.trial hx.regular hx.analytic h₂
  refine ⟨h₃,h₁.add (h₃.smul contDiffAt_const),?_⟩
  filter_upwards [h₄] with t ht
  rw [trialField,input,L.joint_trial] at ht
  exact ht
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LevelRegularity
section -- module Hilbert16.Flags.LayerExposure
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
public def layerShift (x : β) (z : ℂ) := seed (P.equation bg w U.root φ x) d z + P.adjustment bg w φ U i d x z
lemma layer_eq (x : β) : P.layer bg w φ U i d x = prolong (φ x) (lift w) (P.layerShift bg w φ U i d x) := by
  funext z;simp [layer,prolong,provision,layerShift,add_smul,add_assoc]
lemma layer_trial (x : β) (z : ℂ) (s : ℂ) :
    L.trialPoint bg (lift w) (P.input bg (P.provision bg w U.root φ d) x z) s =
    L.aroundPoint bg (lift w) (P.a x) (φ x) (z,seed (P.equation bg w U.root φ x) d z + s) := by
  simp only [input,L.joint_trial,aroundPoint,provision,prolong,add_smul,add_assoc]
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hj : i < Fin.last n)
  (hf : L.RowFreezes bg y A i (U.centerRow i) S)
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf
theorem Data.layer_exposure : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∀ N,L.Exposure ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) bg (lift y) i (U.centerRow i) S P.a (P.atHeight v) ((fun x => ((fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))) x ((P.atHeight v) x,((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) x))) N) ∧
    Tendsto (fun x => fderiv ℝ (L.trialField bg (lift w) (U.centerRow i) ((P.input bg (P.provision bg w U.root φ (d+2))) x ((P.atHeight v) x))) ((P.adjustment bg w φ U i (d+2)) x ((P.atHeight v) x)))
      ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (𝓝 (DiscEstimate.gradient c)) := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have hY := (hQ.drop (by omega)).drop hd'
  let D := fun x => (P.adjustment bg w φ U i (d+2)) x ((P.atHeight v) x)
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,‖D x‖ ≤ (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x :=
    (ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd hj hf).mono fun _ h => (h.2 1).mono fun _ h => h.inside.le
  have hu := hY.select_exposed hr.drop.drop hg hs hM hA h₂ (lift w) hf hd D ht
  have he : (fun x => L.trialPoint bg (lift w) (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).point x) (D x)) = ((fun x => ((fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))) x ((P.atHeight v) x,((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) x))) := by
    funext x;rw [scene_input,P.layer_trial];rfl
  rw [he] at hu
  filter_upwards [hu,hY.row_secant hr.drop.drop hg hs hM hA h₂ hp hf hd hj P.far,ht] with δ hu hh ht
  refine ⟨hu,?_⟩
  have ht := hh.gradient.comp (discs.select ht)
  simp only [comp_def,scene_input] at ht
  exact ht
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerExposure
section -- module Hilbert16.Flags.LayerJets
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
lemma layer_ds (x : β) (u t : ℂ)
    (h : DifferentiableAt ℝ (U.centerRow i ∘ L.aroundPoint bg (lift w) (P.a x) (φ x))
      (u,seed (P.equation bg w U.root φ x) d u+t)) :
    ds (U.centerRow i ∘ L.aroundPoint bg (lift w) (P.a x) (φ x)) (u,seed (P.equation bg w U.root φ x) d u+t) =
      fderiv ℝ (L.trialField bg (lift w) (U.centerRow i) (P.input bg (P.provision bg w U.root φ d) x u)) t := by
  let b := seed (P.equation bg w U.root φ x) d u
  let G := U.centerRow i ∘ L.aroundPoint bg (lift w) (P.a x) (φ x)
  have hh : HasFDerivAt (fun s : ℂ => (u,b+s)) (ContinuousLinearMap.inr ℝ ℂ ℂ) t :=
    (hasFDerivAt_const u t).prodMk ((hasFDerivAt_id t).const_add b)
  have ht : HasFDerivAt (fun s : ℂ => G (u,b+s)) (ds G (u,b+t)) t := h.hasFDerivAt.comp t hh
  have he : L.trialField bg (lift w) (U.centerRow i) (P.input bg (P.provision bg w U.root φ d) x u) =
      fun s => G (u,b+s) := by
    funext s;rw [trialField,P.layer_trial];rfl
  rw [he,ht.fderiv]
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hj : i < Fin.last n)
  (hf : L.RowFreezes bg y A i (U.centerRow i) S)
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf
theorem Data.layer_jets : ∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto ((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (𝓝 0) ∧ ∀ N : ℕ,
    ExpJets ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (overhead i ((fun x => ((fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))) x ((P.atHeight v) x,((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) x))) (P.atHeight v)) (N+1) (P.layerShift bg w φ U i (d+2)) (P.atHeight v) ∧
      ∃ k > 0,∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,L.JetDamped i (((fun x => ((fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))) x ((P.atHeight v) x,((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) x))) x) k
        (∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j (CauchyGreen.dbar ((P.layerShift bg w φ U i (d+2)) x)) ((P.atHeight v) x)‖) := by
  obtain ⟨g,hh⟩ := ha.branch hg hs hp.outer.profile hi
  have ht := ha.seed_limit hg hs hp.outer.profile hi hv (d+2)
  have hr : Tendsto (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) m (𝓝 0) := by
    have he := hv.abs.pow (d+3)
    rw [abs_zero,zero_pow (by omega : d+3 ≠ 0)] at he
    exact he.congr' (.of_forall fun x => by simp [TargetFamily.discSize,scene,atHeight])
  filter_upwards [ha.layer_exposure hg hs hp hi hb hv hM hA h₂ hd hj hf,
    ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd hj hf,
    ha.layer_smooth hg hs hp hi hb hv hM hA h₂ hd hj hf] with δ he hD hR
  have h₀ : (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ m := TargetFamily.part_le
  have ht' : Tendsto ((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (𝓝 0) := by
    have hu := (ht.mono_left h₀).add (squeeze_zero_norm' ((hD.2 0).mono fun _ h => h.inside.le) (hr.mono_left h₀))
    rw [add_zero] at hu;exact hu
  refine ⟨ht',fun N => ?_⟩
  have H := he.1 (N+1)
  obtain ⟨H₁,H₂⟩ := H.joint hg ht' ((hb.regular hv).filter_mono h₀) (hb.expjets hv h₀ H.site.late _)
  have H₃ : ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,∀ᶠ t in 𝓝 ((P.atHeight v) x,((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) x),L.Balanced bg (((fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))) x t) :=
    .of_forall fun _ => .of_forall fun _ => L.joint_balanced bg _ _
  have H₄ := (H.site.chart (x:=fun x => ((P.atHeight v) x,((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) x)) H₃ H₁ H₂).1
  have H₅ : ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,ContDiffAt ℝ (N+1:ℕ) ((P.layerShift bg w φ U i (d+2)) x) ((P.atHeight v) x) ∧
      ∀ᶠ t in 𝓝 ((P.atHeight v) x), U.centerRow i (((fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))) x (t,(P.layerShift bg w φ U i (d+2)) x t)) = 0 := by
    filter_upwards [hR (N+1) (by omega),(Corrects.agrees hg hs hp.outer.profile ha hh).filter_mono h₀]
      with x hx hh
    refine ⟨(hh.smooth_seed (point_re _ _) (d+2) _).add hx.1,?_⟩
    filter_upwards [hx.2.2] with t ht
    rw [input,P.layer_eq] at ht
    exact ht
  have hunit : IsUnit (DiscEstimate.gradient (c:ℂ)) := by
    have hc : (c:ℂ) ≠ 0 := hp.outer.profile.unit
    refine ⟨⟨_,DiscEstimate.gradient (c:ℂ)⁻¹,?_,?_⟩,rfl⟩
    · ext t;change (c:ℂ)*((c:ℂ)⁻¹*t) = t;rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
    ext t;change (c:ℂ)⁻¹*((c:ℂ)*t) = t;rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  have H₆ : Tendsto (fun x => ds (U.centerRow i ∘ ((fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))) x) ((P.atHeight v) x,((fun x => (P.layerShift bg w φ U i (d+2)) x ((P.atHeight v) x))) x)) ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (𝓝 (DiscEstimate.gradient c)) :=
    he.2.congr' (H₄.regular.mono fun x h => (P.layer_ds bg w φ U i (d+2) x ((P.atHeight v) x) ((P.adjustment bg w φ U i (d+2)) x ((P.atHeight v) x)) (h.differentiableAt (by simp))).symm)
  have H₇ := H.site.implicit (s:=(P.layerShift bg w φ U i (d+2))) H₃ H₁ H₂ (H₅.mono fun _ h => h.2) (H₅.mono fun _ h => h.1)
    (ExpBound.bounded H.site.late (ht'.norm.eventually_le_const (lt_add_one _))) ⟨hunit.unit,H₆⟩
  exact ⟨H₇.1,H₇.2.2⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerJets
section -- module Hilbert16.Flags.JetHeight
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {z : Point n Y} {t : ℂ} {r C u : ℝ}
theorem JetDamped.exponential (h : L.JetDamped i z r u) (hc : L.Compensation i z r (jetPrice i z t C)) :
    u ≤ Real.exp (-C*(expense i z+costHeight i t)) := by
  cases h with
  | zero => exact (Real.exp_pos _).le
  | cutoff j s hj ho hl hs hb =>
    have hd := (hc.dominates j s hj ho hl hs).2
    rw [jetPrice_mul hc.nonneg] at hd
    apply hb.trans
    rw [Real.exp_le_exp,neg_mul,neg_mul]
    exact neg_le_neg hd
theorem JetDamped.height (h : L.JetDamped i z r u) (ht : t.im ≠ 0) (hi : i ≠ Fin.last n)
    (k : ℕ) (hc : L.Compensation i z r (jetPrice i z t k)) : u ≤ |t.im|^k := by
  have ha : 0 < |t.im| := abs_pos.mpr ht
  have he : -Real.log |t.im| ≤ costHeight i t := by
    rw [costHeight,if_neg hi,← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr ha) (le_add_of_nonneg_left zero_le_one)
  apply (h.exponential hc).trans
  conv_rhs => rw [← Real.exp_log ha,← Real.exp_nat_mul]
  rw [Real.exp_le_exp,neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by unfold expense; linarith [hc.nonneg]) (Nat.cast_nonneg _)
end Hilbert16.Flags.Layout
namespace Hilbert16.Flags.DiscEstimate
open CauchyGreen
variable {z : ℂ} {F G : ℂ → ℂ} {N k : ℕ} {M : ℝ}
lemma difference (hf : ContDiffAt ℝ (N+1:ℕ) F z) (hg : ContDiffAt ℝ (N+1:ℕ) G z)
    (h : ‖F z-G z‖ ≤ M)
    (hd : ∀ k ≤ N,‖iteratedFDeriv ℝ k (dbar F) z‖ + ‖iteratedFDeriv ℝ k (dbar G) z‖ ≤ M) :
    DiscData N (F-G) z M := by
  refine ⟨hf.sub hg,h,fun j hj => ?_⟩
  have he : dbar (F-G) =ᶠ[𝓝 z] dbar F - dbar G := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with w hu hv
    simp only [dbar,Pi.sub_apply,fderiv_sub (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp)),sub_apply]
    ring
  have hu := dbar_contDiffAt (n:=N) (by simpa only [Nat.cast_add,Nat.cast_one] using hf)
  have hv := dbar_contDiffAt (n:=N) (by simpa only [Nat.cast_add,Nat.cast_one] using hg)
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_sub_apply (hu.of_le (by exact_mod_cast hj)) (hv.of_le (by exact_mod_cast hj))]
  exact (norm_sub_le _ _).trans (hd j hj)
lemma no_defect (h : AnalyticAt ℂ F z) (k : ℕ) : iteratedFDeriv ℝ k (dbar F) z = 0 := by
  have he : dbar F =ᶠ[𝓝 z] 0 := h.eventually_analyticAt.mono fun _ h => dbar_eq_zero h.differentiableAt
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero]
  rfl
end Hilbert16.Flags.DiscEstimate
end
end -- module Hilbert16.Flags.JetHeight
section -- module Hilbert16.Flags.CentreGap
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Transfer.Tree
open Flags Layout
variable {Y : Type} {n : ℕ} (D : Tree n Y (n+1)) (i : Fin (n+1))
public def centerGap := D.centerRow i - if i = 0 then D.centerValue ∘ Prod.snd else D.centerRow (prev i)
lemma centerRow_last : D.centerRow (Fin.last n) = D.root := by
  simp only [centerRow,Fin.val_last,Nat.sub_self,List.replicate_zero,rows]
lemma row_prev (hi : i ≠ 0) : D.rows (List.replicate (n-i.val) 0 ++ [0]) = D.centerRow (prev i) := by
  have hu := i.isLt
  have hv : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
  have he : n - (prev i).val = (n-i.val)+1 := by change n-(i.val-1) = _;omega
  rw [centerRow,he,List.replicate_add,List.replicate_one]
end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout
open Transfer Expansion Metric Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)}
  {y : Y} {ord : β × ℂ → Y}
public def FlankGaps (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : Y) (D : Tree n Y (n+1)) (A : ℝ) :=
  ∃ J ∈ 𝓝 y,∃ k,∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ}
    (T : L.Moving m A B U p) {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord →
      ∀ i,Decays (T.flank i k) (T.re i) (T.eval ord (D.centerGap i))
theorem Development.flank_gaps [IsScalarTower ℝ ℂ Y] [ProperSpace Y]
    (h : L.Development bg J D) (hc : D.Cleared J 0) (hj : J ∈ 𝓝 y) :
    ∀ᶠ A in atTop,L.FlankGaps bg y D A := by
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  let K := closedBall y r
  let E := D.eraseAt le_rfl 0
  have hK := h.restrict hh
  have hE : L.Development bg K E := hK.plus (Development.atom _ ((hK.legal.analytic_array _).neg))
  have h₀ : EqOn E.centerValue 0 K := by rw [Tree.center_array,Tree.eraseAt_coeff];exact fun _ _ => rfl
  have hv : E.Cleared K 0 := (hc.mono hh).erase le_rfl
  obtain ⟨k,hk⟩ := (hE.trim hv).side.center_fits hE.legal hv h₀ (isCompact_closedBall _ _)
  filter_upwards [hk] with A hk
  refine ⟨K,closedBall_mem_nhds _ hr,k,fun {β m} _ {B U p} T {ord O} hi i => ?_⟩
  let R := T.bands ord K E
  have hm := T.match_bands E K ord
  have hd := hk T hi hm i (Fin.le_last i)
  change T.FastTail R i k (List.replicate (n-i.val) 0) (Moving.raw R (List.replicate (n-i.val) 0)) at hd
  have hr (u : List ℝ) : Moving.raw R u = T.eval ord (E.rows u) := hm.rows u
  rw [Moving.FastTail,Moving.child,hr,hr] at hd
  change Decays _ _ (if i = 0 then T.eval ord (E.centerRow i)
    else T.eval ord (E.centerRow i)-T.eval ord (E.rows (List.replicate (n-i.val) 0 ++ [0]))) at hd
  by_cases he : i = 0
  · rw [if_pos he,show E = _ from rfl,Tree.erase_centerRow] at hd
    simpa only [Tree.centerGap,if_pos he] using hd
  rw [if_neg he,E.row_prev i he,show E = _ from rfl,Tree.erase_centerRow,Tree.erase_centerRow] at hd
  have ht : T.eval ord (D.centerGap i) = T.eval ord (D.centerRow i-D.centerValue ∘ Prod.snd)-
      T.eval ord (D.centerRow (prev i)-D.centerValue ∘ Prod.snd) := by
    rw [Tree.centerGap,if_neg he]
    funext x
    simp only [Moving.eval,Pi.sub_apply]
    abel
  rw [ht];exact hd
theorem LocalResolved.flank_gaps [IsScalarTower ℝ ℂ Y] [ProperSpace Y] (h : L.LocalResolved bg y D) :
    ∀ᶠ A in atTop,L.FlankGaps bg y D A := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.flank_gaps he.cleared hj
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.CentreGap
section -- module Hilbert16.Flags.LayerRoot
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
lemma layerShift_last (x : β) : P.layerShift bg w φ U (Fin.last n) d x =
    solveAt (P.equation bg w U.root φ x) d := by
  funext z
  unfold layerShift adjustment nearest solveAt
  rw [U.centerRow_last]
  refine congrArg _ (congrArg nearestZero (funext fun t => ?_))
  rw [trialField,P.layer_trial];rfl
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
include hg hs hp hi ha hb hv h₂ hd
theorem Data.last_layer (δ : ℝ) :
    ∀ᶠ x in ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p (Fin.last n) δ,SafeAt ((P.equation bg w U.root φ) x) (d+2) ((P.atHeight v) x) ∧
      AnalyticAt ℂ ((P.layerShift bg w φ U) (Fin.last n) (d+2) x) ((P.atHeight v) x) := by
  let e := ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p (Fin.last n) δ
  have hh : Tendsto id e m := tendsto_id.mono_left TargetFamily.part_le
  let R := P.reindex hh
  have hh' : R.Zoned bg w U.root φ v A p (d+2) := TargetFamily.part_here.mono fun x hx => hx.1
  have hd' : p+5 ≤ ((d+2:ℕ):ℝ) := by push_cast;linarith
  have h₁ := (ha.reindex hh).admitted hg hs hp.outer (hb.reindex hh) (hv.comp hh) h₂ (show p+4 ≤ ((d+2:ℕ):ℝ) by linarith) hh' hi
  have h₂ := (ha.reindex hh).side_holomorphic hg hs hp.outer hi (hb.reindex hh) (hv.comp hh) h₂ hd' hh'
  filter_upwards [h₁.safe,h₂] with x h₁ h₂
  rw [P.layerShift_last];exact ⟨h₁,h₂.1⟩
include hM hA in
theorem Data.all_layers (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p i δ,‖(P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)‖ ≤ (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x ∧
      L.trialField bg (lift w) (U.centerRow i) (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).point x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)) = 0 := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ => ?_
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ hd δ] with x hx
    obtain ⟨hh,he,_⟩ := hx.1
    rw [← P.layerShift_last,dist_eq_norm,layerShift,add_sub_cancel_left] at hh
    refine ⟨hh.trans (half_le_self (by positivity)),?_⟩
    rw [trialField,P.scene_input,P.layer_trial,U.centerRow_last]
    rw [← P.layerShift_last] at he
    exact he
  obtain ⟨S,hS⟩ := hf i hj
  filter_upwards [ha.layer_disc hg hs hp hi hb hv hM hA h₂ (by linarith : p ≤ (d:ℝ)) hj hS] with δ hδ
  filter_upwards [hδ.2 0] with x hx
  rw [P.scene_input]
  exact ⟨hx.inside.le,hx.zero⟩
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerRoot
section -- module Hilbert16.Flags.RecedingJets
noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : Filter β} {z : β → ℂ}
    {y u : E} {f g : β → ℂ → E} {N : ℕ}
public structure RecedingJets (m : Filter β) (y : E) (N : ℕ) (f : β → ℂ → E) (z : β → ℂ) : Prop where
  smooth : ∀ᶠ x in m,ContDiffAt ℝ N (f x) (z x)
  value : Tendsto (fun x => f x (z x)) m (𝓝 y)
  jets : ∀ k,0 < k → k ≤ N → Tendsto (fun x => ‖iteratedFDeriv ℝ k (f x) (z x)‖) m (𝓝 0)
lemma RecedingJets.add (h : RecedingJets m y N f z) (t : RecedingJets m u N g z) :
    RecedingJets m (y+u) N (f+g) z := by
  refine ⟨(h.smooth.and t.smooth).mono fun _ a => a.1.add a.2,h.value.add t.value,fun k hk hh => ?_⟩
  have hv := (h.jets k hk hh).add (t.jets k hk hh)
  rw [add_zero] at hv
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [h.smooth,t.smooth] with x hx ht
  rw [Pi.add_apply,iteratedFDeriv_add_apply (hx.of_le (by exact_mod_cast hh)) (ht.of_le (by exact_mod_cast hh))]
  exact norm_add_le _ _
lemma RecedingJets.mono (h : RecedingJets m y N f z) {q : Filter β} (hq : q ≤ m) :
    RecedingJets q y N f z :=
  ⟨h.smooth.filter_mono hq,h.value.mono_left hq,fun k hk hN => (h.jets k hk hN).mono_left hq⟩
lemma RecedingJets.comp (h : RecedingJets m y N f z) {G : E → F} (hG : ContDiffAt ℝ N G y) :
    RecedingJets m (G y) N (fun x => G ∘ f x) z := by
  have ha := h.value.eventually (hG.eventually (by simp))
  refine ⟨(h.smooth.and ha).mono fun _ hh => hh.2.comp _ hh.1,
    hG.continuousAt.tendsto.comp h.value,fun k hk hh => ?_⟩
  let B := (∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j G y‖) + 1
  have hb : ∀ᶠ x in m,∀ j ≤ k,‖iteratedFDeriv ℝ j G (f x (z x))‖ ≤ B := by
    simp_rw [← Finset.mem_Iic]
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj' := (Finset.mem_Iic.mp hj).trans hh
    have he := (hG.continuousAt_iteratedFDeriv (by exact_mod_cast hj')).norm.tendsto.comp h.value
    exact he.eventually_le_const (lt_of_le_of_lt (Finset.single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j G y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))) (lt_add_one _))
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ => he.trans_le (norm_nonneg _),fun ε he => ?_⟩
  have he' : ∀ᶠ t in 𝓝[>] (0:ℝ),(k.factorial:ℝ)*B*t^k < ε := by
    have ht : Continuous (fun t : ℝ => (k.factorial:ℝ)*B*t^k) := by fun_prop
    exact ((ht.continuousAt.tendsto (x:=0)).eventually_lt_const (by simpa only [zero_pow hk.ne',mul_zero] using he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,he⟩ := ((Layout.TestPath.small_parameters one_pos).and he').exists
  have ht' : ∀ᶠ x in m,∀ j ∈ Finset.Icc 1 k,‖iteratedFDeriv ℝ j (f x) (z x)‖ ≤ t^j :=
    (eventually_all_finset _).mpr fun j hj => (h.jets j (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hh)).eventually_le_const
      (pow_pos ht.1 _)
  filter_upwards [h.smooth,ha,hb,ht'] with x hx ha hb hc
  exact (Transfer.Gevrey.jet_comp hx ha hh (fun j hj hk => hc j (Finset.mem_Icc.mpr ⟨hj,hk⟩)) hb).trans_lt he
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.RecedingJets
section -- module Hilbert16.Flags.RecedingArc
noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable {P bg w F φ} {v : β → ℝ} {d : ℕ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hv : Tendsto v m (𝓝 0))
variable (hb : P.Around φ) (N : ℕ)
include ha hv
omit [l.NeBot] in
include hb in
lemma Data.original_jets : RecedingJets m (lift y) N φ (P.atHeight v) := by
  have h₁ : Tendsto (fun x => dist ((P.atHeight v) x) (P.u x:ℂ)) m (𝓝 0) := by
    have ht := hv.abs
    rw [abs_zero] at ht
    exact ht.congr' (.of_forall fun _ => by simp [atHeight,Flags.point,dist_eq_norm])
  have ht : Tendsto (fun x => φ x (P.u x)) m (𝓝 (lift y)) := by
    have h : Continuous (Complexify.lift (I:=ι)) := by unfold Complexify.lift;fun_prop
    exact (h.continuousAt.tendsto.comp P.near).congr' (ha.center.mono fun _ h => h.symm)
  have hh := hb.transport h₁ 0 (by simpa only [iteratedDeriv_zero] using ht)
  simp only [iteratedDeriv_zero] at hh
  refine ⟨(hb.regular hv).mono (fun _ h => h.restrictScalars.contDiffAt),hh,fun k hk _ => ?_⟩
  have hu := (hb.transport h₁ k (ha.negligible k hk)).norm
  rw [norm_zero] at hu
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((hb.regular hv).mono fun _ h => ExpJets.real_complex h k) hu
include hg hs hp hi in
lemma Data.seed_recedes (d : ℕ) : RecedingJets m 0 N (fun x => seed ((P.equation bg w F φ) x) d) (P.atHeight v) := by
  refine ⟨?_,ha.seed_limit hg hs hp hi hv d,fun k _ _ => ha.seed_jets hg hs hp hi hv d k⟩
  filter_upwards [(ha.vertical hg hs hp hi hv).real] with x hx
  rw [seed_field]
  exact (Vertical.analytic _ _ _ hx).contDiffAt
omit [l.NeBot] ha hv in
lemma prolong_jets {σ : β → ℂ → ℂ} (h : RecedingJets m (lift y) N φ (P.atHeight v))
    (ht : RecedingJets m 0 N σ (P.atHeight v)) (w : ι → ℝ) :
    RecedingJets m (lift y) N (fun x => prolong (φ x) (lift w) (σ x)) (P.atHeight v) := by
  let J := fun t : ℂ => t • lift w
  have ha : ContDiffAt ℝ N J 0 := by unfold J;fun_prop
  have hh := h.add (ht.comp ha)
  rw [show J 0 = 0 by simp [J],add_zero] at hh
  exact hh
include hg hs hp hi hb in
theorem Data.provision_recedes (d : ℕ) : RecedingJets m (lift y) N (P.provision bg w F φ d) (P.atHeight v) :=
  prolong_jets N (ha.original_jets hv hb N) (ha.seed_recedes hg hs hp hi hv N d) w
include hg hs hp hi hb in
theorem Data.provision_bg (d : ℕ) {i : Fin (n+1)} (hj : L.dep i) :
    RecedingJets m (bg i (lift y)) N (fun x => bg i ∘ P.provision bg w F φ d x) (P.atHeight v) :=
  (ha.provision_recedes hg hs hp hi hv hb N d).comp (hg i hj).restrictScalars.contDiffAt
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.RecedingArc
section -- module Hilbert16.Flags.LayerData
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot Expansion Metric
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
theorem Data.layer_defects : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    ContDiffAt ℝ (N+1:ℕ) (((P.layerShift bg w φ U) i (d+2)) x) ((P.atHeight v) x) ∧
    ∀ j ≤ N,‖iteratedFDeriv ℝ j (CauchyGreen.dbar (((P.layerShift bg w φ U) i (d+2)) x)) ((P.atHeight v) x)‖ ≤ |v x|^q := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ N q => ?_
    filter_upwards [ha.last_layer hg hs hp hi hb hv h₂ hd δ] with x hx
    refine ⟨hx.2.restrictScalars.contDiffAt,fun j _ => ?_⟩
    rw [DiscEstimate.no_defect hx.2,norm_zero];positivity
  obtain ⟨S,hS⟩ := hf i hj
  have hd₀ : p ≤ (d:ℝ) := by linarith
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  filter_upwards [ha.layer_jets hg hs hp hi hb hv hM hA h₂ hd₀ hj hS,
    ha.layer_exposure hg hs hp hi hb hv hM hA h₂ hd₀ hj hS,TestPath.small_parameters one_pos] with δ hg' he hδ N q
  obtain ⟨h₁,t,ht,h₂'⟩ := hg'.2 N
  filter_upwards [h₁.regular,h₂',(he.1 0).site.costs t ht q,hQ.active_height hr hg hs hM hA h₂ hδ hj] with x hx hD hC hh
  have he := hD.height hh hj.ne q hC
  change _ ≤ |((P.atHeight v) x).im|^q at he
  rw [show ((P.atHeight v) x).im = v x from point_im _ _] at he
  exact ⟨hx,fun j hj => (Finset.single_le_sum (f:=fun k => ‖iteratedFDeriv ℝ k (CauchyGreen.dbar (((P.layerShift bg w φ U) i (d+2)) x)) ((P.atHeight v) x)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))).trans he⟩
theorem Data.layer_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N q : ℕ,N+q ≤ d+3 → ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    DiscEstimate.DiscData N ((P.adjustment bg w φ U) i (d+2) x) ((P.atHeight v) x) (2*|v x|^q) := by
  filter_upwards [ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i] with δ hD hN N q hq
  have h₀ : (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ m := TargetFamily.part_le
  have ht : ∀ᶠ x in m,∀ j ∈ Finset.Iic N,
      ‖iteratedFDeriv ℝ j (CauchyGreen.dbar (seed ((P.equation bg w U.root φ) x) (d+2))) ((P.atHeight v) x)‖ ≤ |v x|^q := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj := Finset.mem_Iic.mp hj
    filter_upwards [(ha.seed_defects hg hs hp.outer.profile hi hv (d+2) j q (by omega)).bound one_pos] with x hx
    simpa only [norm_norm,one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ |v x|^q)] using hx
  filter_upwards [hD N q,hN,ht.filter_mono h₀,(ha.seed_recedes hg hs hp.outer.profile hi hv (N+1) (d+2)).smooth.filter_mono h₀,
    (hv.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)).filter_mono h₀] with x hx he ht hR hu
  have ha : (P.adjustment bg w φ U) i (d+2) x = ((P.layerShift bg w φ U) i (d+2)) x - seed ((P.equation bg w U.root φ) x) (d+2) := by funext t; simp [layerShift]
  rw [ha,two_mul]
  refine DiscEstimate.difference hx.1 hR ?_ (fun j hj => add_le_add (hx.2 j hj) (ht j (Finset.mem_Iic.mpr hj)))
  have hh := he.1
  rw [ha,Pi.sub_apply] at hh
  have hp : (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x = |v x|^(d+3) := by simp only [TargetFamily.discSize,scene,atHeight,point_im]
  rw [hp] at hh
  exact (hh.trans (pow_le_pow_of_le_one (abs_nonneg _) hu (by omega))).trans (le_add_of_nonneg_right (by positivity))
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerData
section -- module Hilbert16.Flags.GapTargets
noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer Expansion
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p q ε : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {Q : β → Gaussian.Request ι d}
  {i : Fin (n+1)} {U : Tree n (ι → ℂ) (n+1)} {J K : Set (ι → ℂ)} {k : ℕ}
public def overlap (P : L.TargetFamily m B (Y := ι → ℂ)) (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :=
  P.part A p i δ ⊓ P.part A p (prev i) δ
lemma Tested.on_overlap (T : P.Tested bg J K k A q p) (hi : i ≠ 0)
    {R : β × ℂ → Prop} (hr : ∀ᶠ x in T.family.flank i k,R x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in P.overlap A p i δ,R (P.select x) := by
  obtain ⟨ε,he,hr⟩ := hr
  filter_upwards [TestPath.small_parameters he,TestPath.small_parameters one_pos] with δ he hd
  let S := T.family
  have ha := ((T.part i hd).mono_left (show P.overlap A p i δ ≤ P.part A p i δ from inf_le_left)).mono_right (S.active_zone i δ k)
  have hb := (T.part (prev i) hd).mono_left (show P.overlap A p i δ ≤ P.part A p (prev i) δ from inf_le_right)
  filter_upwards [ha.eventually hr,ha.eventually (S.here _ _),hb.eventually (S.here _ _)] with x hr h₁ h₂
  apply hr
  refine lt_of_lt_of_le (lt_of_not_ge fun h => ?_) he.2
  exact h₂.1.2 i (prev_lt hi) (((S.D x).core_iff hd).mpr ⟨(S.D x).zone_sector i h₁.1,h⟩)
variable [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
  (hG : L.FlankGaps bg (lift y) U A) (hi : i ≠ 0)
include h ht hg hs hM hA hp hG hi
theorem TargetJets.overlap_gaps :
    ∃ c > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate (P.overlap A p i δ) (height i ∘ P.point) (U.centerGap i ∘ P.point) c := by
  rcases m.eq_or_neBot with hb|hb
  · refine ⟨1,one_pos,Eventually.of_forall fun _ => ⟨0,?_⟩⟩
    simp [TargetFamily.overlap, TargetFamily.part, hb]
  obtain ⟨J,hj,s,hh⟩ := hG
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA hj s hp
  obtain ⟨c,hc,C,hd⟩ := hh T.family T.inputs i
  refine ⟨c,hc,?_⟩
  filter_upwards [T.on_overlap hi hd] with δ hd
  refine ⟨C,?_⟩
  filter_upwards [hd,T.same_point.filter_mono (inf_le_left.trans part_le)] with x hx he
  simp only [comp_apply,← he];exact hx
variable (w : ι → ℂ) (hd : p ≤ (d:ℝ))
include hd
theorem TargetJets.overlap_trials :
    ∃ c > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate (discs (P.overlap A p i δ) (P.discSize (d+3))) (height i ∘ ((fun x : β × ℂ => L.trialPoint bg w (P.point (Prod.fst x)) (Prod.snd x)))) (U.centerGap i ∘ ((fun x : β × ℂ => L.trialPoint bg w (P.point (Prod.fst x)) (Prod.snd x)))) c := by
  have he : ∀ᶠ x in m,(P.discSize (d+3)) x ≤ 1*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h,one_mul];exact le_rfl
  obtain ⟨c,hc,hh⟩ := (h.sweep w he).overlap_gaps (ht.sweep w he) hg hs hM hA
    (hp.trans (lt_add_one p).le) hG hi
  obtain ⟨ε,hε,C,hC⟩ := ((TestPath.small_parameters one_pos).and hh).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ
  have hu (j : Fin (n+1)) := h.part_discs (i:=j) (A:=A) ht hg hs w he (by linarith [hM.large]) hp (lt_add_one p) hd
    hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have H : discs (P.overlap A p i δ) (P.discSize (d+3)) ≤ (P.sweep bg w (P.discSize (d+3))).overlap A (p+1) i ε :=
    le_inf ((discs.mono_base inf_le_left).trans (hu i)) ((discs.mono_base inf_le_right).trans (hu _))
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono H,(h.sweep_point w he).filter_mono (H.trans (inf_le_left.trans part_le))]
    with x hx hz
  simp only [comp_apply,hz] at hx;exact hx
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.GapTargets
section -- module Hilbert16.Flags.LayerGap
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot Expansion Metric
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
  (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
include hg hs hp hi ha hb hv hM hA h₂ hd hf hG hj
theorem Data.layer_gap :
    ∃ t > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate ((TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (height i ∘ ((fun x => L.trialPoint bg (lift w) (TargetFamily.point (P.scene bg (P.provision bg w U.root φ (d+2)) v) x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)))))
      (fun x => (P.layerShift bg w φ U) i (d+2) x ((P.atHeight v) x) - (P.layerShift bg w φ U) (prev i) (d+2) x ((P.atHeight v) x)) t := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have hY := (hQ.drop (by omega)).drop hd'
  have hd₀ : p ≤ (d:ℝ) := by linarith
  obtain ⟨t,ht,h⟩ := hY.overlap_trials hr.drop.drop hg hs hM hA h₂ hG hj (lift w) hd₀
  have hj' := (prev_lt hj).trans_le (Fin.le_last i)
  obtain ⟨S,hS⟩ := hf _ hj'
  refine ⟨t,ht,?_⟩
  filter_upwards [h,ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i,
    ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd₀ hj' hS] with δ h hx hy
  obtain ⟨W,hW⟩ := h
  have h₁ := hx.filter_mono (show (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ _ from inf_le_left)
  have h₂ := (hy.2 0).filter_mono (show (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ _ from inf_le_right)
  let C := ‖DiscEstimate.gradient (c:ℂ)⁻¹‖/(1-(1/2:ℝ))
  refine ⟨C+W,?_⟩
  filter_upwards [h₁,h₂,discs.every.mp hW] with x h₁ h₂ h₃
  let u := (P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)
  let b := (P.adjustment bg w φ U) (prev i) (d+2) x ((P.atHeight v) x)
  have he := h₂.trial.distance (mem_closedBall_zero_iff.mpr h₁.1) (mem_closedBall_zero_iff.mpr h₂.inside.le)
  rw [h₂.zero,sub_zero,dist_eq_norm] at he
  have hZ : L.trialField bg (lift w) (U.centerRow (prev i)) (P.input bg (P.provision bg w U.root φ (d+2)) x ((P.atHeight v) x)) u =
      -U.centerGap i (((fun x => L.trialPoint bg (lift w) (TargetFamily.point (P.scene bg (P.provision bg w U.root φ (d+2)) v) x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)))) x) := by
    rw [Tree.centerGap,if_neg hj,Pi.sub_apply,neg_sub,
      show U.centerRow i (((fun x => L.trialPoint bg (lift w) (TargetFamily.point (P.scene bg (P.provision bg w U.root φ (d+2)) v) x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)))) x) = 0 from h₁.2,sub_zero]
    simp only [trialField,scene_input];rfl
  rw [hZ,norm_neg] at he
  have he' : ‖u-b‖ ≤ C * ‖U.centerGap i (((fun x => L.trialPoint bg (lift w) (TargetFamily.point (P.scene bg (P.provision bg w U.root φ (d+2)) v) x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)))) x)‖ := he
  have hc : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh := h₃ u h₁.1
  change ‖U.centerGap i (((fun x => L.trialPoint bg (lift w) (TargetFamily.point (P.scene bg (P.provision bg w U.root φ (d+2)) v) x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)))) x)‖ ≤ Real.exp (W-t*height i (((fun x => L.trialPoint bg (lift w) (TargetFamily.point (P.scene bg (P.provision bg w U.root φ (d+2)) v) x) ((P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x)))) x)) at hh
  rw [layerShift,layerShift,add_sub_add_left_eq_sub,comp_apply,add_sub_assoc,Real.exp_add]
  exact he'.trans (mul_le_mul hc hh (norm_nonneg _) (Real.exp_pos _).le)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerGap
section -- module Hilbert16.Flags.TinyScene
noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {P Q R : L.TargetFamily m B (Y:=Y)}
lemma Shift.symm (h : P.Shift Q d) : Q.Shift P d :=
  ⟨h.anchor.symm,h.place.symm,fun i => (h.speed i).symm,by rw [h.place];exact h.height,fun j hj => by
    have hh := (h.bound j hj).neg_left
    simpa only [h.place,neg_sub] using hh⟩
lemma Shift.trans (h : P.Shift Q d) (g : Q.Shift R d) : P.Shift R d :=
  ⟨g.anchor.trans h.anchor,g.place.trans h.place,fun i => (g.speed i).trans (h.speed i),h.height,fun j hj => by
    have ht := g.bound j hj
    rw [h.place] at ht
    have hh := h.bound j hj
    rw [h.place] at hh
    simpa only [sub_add_sub_cancel] using ht.add hh⟩
end Hilbert16.Flags.Layout.TargetFamily
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
open Expansion
omit [Fintype ι] in
lemma scene_scalar (S T : β → ℂ → ℂ) (x : β) (ht : S x (P.atHeight v x) = T x (P.atHeight v x)) :
    (P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v).point x =
    (P.scene bg (fun x => prolong (φ x) (lift w) (T x)) v).point x := by
  simp only [scene_input,input,prolong,ht]
lemma scene_trial (x : β) :
    (P.scene bg (P.layer bg w φ U i d) v).point x = L.trialPoint bg (lift w)
      ((P.scene bg (P.provision bg w U.root φ d) v).point x) (P.adjustment bg w φ U i d x (P.atHeight v x)) := by
  rw [scene_input,scene_input,input,input,L.joint_trial]
  rfl
lemma scene_layer (S : β → ℂ → ℂ) (x : β) (ht : S x (P.atHeight v x) = P.layerShift bg w φ U i d x (P.atHeight v x)) :
    (P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v).point x = (P.scene bg (P.layer bg w φ U i d) v).point x := by
  rw [scene_input,scene_input,input,input,P.layer_eq]
  simp only [prolong,ht]
variable {P bg w φ U i d v}
lemma scene_tiny {q : Filter β} {S T : β → ℂ → ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (ha : Tendsto (((fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)) S).ord q (𝓝 (lift y))) (hb : Tendsto (((fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)) T).ord q (𝓝 (lift y)))
    (he : Decays q (height i ∘ (((fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)) S).point) (fun x => T x (P.atHeight v x)-S x (P.atHeight v x))) :
    (((fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)) S).TinyMove (((fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)) T) q i := by
  obtain ⟨t,ht,C,hC⟩ := he
  refine ⟨rfl,rfl,fun j hj _ => ?_⟩
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj).contDiffAt (n:=1)).exists_lipschitzOnWith
  let D := (K:ℝ)*‖lift w‖
  refine ⟨t,ht,D+C,?_⟩
  filter_upwards [hC,ha.eventually hJ,hb.eventually hJ] with x hx ha hb
  have hh := hK.dist_le_mul _ hb _ ha
  rw [dist_eq_norm,dist_eq_norm] at hh
  refine hh.trans ?_
  rw [add_sub_assoc,Real.exp_add]
  have hu : ‖(((fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)) T).ord x-(((fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)) S).ord x‖ = ‖lift w‖ * ‖T x (P.atHeight v x)-S x (P.atHeight v x)‖ := by
    change ‖(_+_ • lift w)-(_+_ • lift w)‖ = _
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rfl
  rw [hu,← mul_assoc]
  exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)) hx (norm_nonneg _) (Real.exp_pos _).le
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.TinyScene
section -- module Hilbert16.Flags.Zone.Nearby
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
variable {J : Set Y} (h : P.ZoneBounds i A p q d)
include h
lemma ZoneBounds.moving_side (hq : 0 ≤ q)
    (hG : P.MotionGap U δ) (S : P.Attains bg K)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    (U.side i A q - P.side i A q) =O[m] (P.weight i * (P.speed i * δ)) := by
  have hv (j) (hj : j ≤ i) := (hG.path_difference S (h.width.mono fun _ hv => hv.le) hd hj).trans (h.forward.smaller hj)
  have he (j) (hj : j ≤ i) := exp_change (h.amplitude j hj) (hv j hj) hd
  have hc := correction_change hq h.large (h.amplitude i le_rfl) (hv i le_rfl) hd
  have hu := IsBigO.sum (s := Finset.Iio i) fun j hj => he j (Finset.mem_Iio.mp hj).le
  refine (((he i le_rfl).sub (hu.const_mul_left (A:ℂ))).sub hc).congr_left fun x => ?_
  simp only [Pi.sub_apply,comp_apply,side,sideFn,path,Finset.sum_apply,Finset.sum_sub_distrib]
  ring
omit h in
private lemma _h15345_side_survives {a b : ℂ} {t W R x C : ℝ}
    (ht : 0 < t) (hW : 0 < W) (hr : R*W ≤ a.re*t)
    (he : ‖b-a‖ ≤ C * |W*x|) (hc : C*|t*x| < R) : 0 < b.re := by
  rw [abs_mul,abs_of_pos hW] at he
  rw [abs_mul,abs_of_pos ht] at hc
  have hu : a.re - b.re ≤ ‖b-a‖ := by
    rw [norm_sub_rev]; exact Complex.re_le_norm (a-b)
  have hh : (a.re-b.re)*t < a.re*t := calc
    _ ≤ C * (W*|x|) * t := mul_le_mul_of_nonneg_right (hu.trans he) ht.le
    _ = C * (t*|x|) * W := by ring
    _ < R*W := mul_lt_mul_of_pos_right hc hW
    _ ≤ _ := hr
  linarith [lt_of_mul_lt_mul_right hh ht.le]
theorem ZoneBounds.moving_zone (hq : 0 ≤ q) (hpq : p < q)
    (hG : P.MotionGap U δ) (S : P.Attains bg K) (T : U.Attains bg J)
    (hd : Tendsto (P.speed i^(d+1) * (P.speed i * δ)) m (𝓝 0)) :
    ∀ᶠ x in m,U.place x ∈ L.strictZone (U.anchor x) (U.background x) A B q i := by
  have hk := zoneReserve_pos (d := d) hpq
  have hu : (P.speed i * δ) =O[m] (P.speed i^(d+1) * (P.speed i * δ)) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [(h.forward.grows i).eventually_ge_atTop 1] with x hx
    change _ ≤ ‖P.speed i x^(d+1) * (P.speed i * δ) x‖
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_pow₀ hx).trans (le_abs_self _))
  have ht := hu.trans_tendsto hd
  have hw := h.width.mono fun _ hv => hv.le
  have hf := hG.path_difference S hw ht le_rfl
  have he := ((isBigO_refl (P.speed i^(d+1)) m).mul hf.norm_left).trans_tendsto hd
  obtain ⟨C,hC⟩ := (h.moving_side hq hG S ht).bound
  have hh : Tendsto (fun x => C*|(P.speed i^(d+1) * (P.speed i * δ)) x|) m (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hd.abs.const_mul C
  filter_upwards [U.lower,hG.width S T hw h.angle ht,h.angle,h.cosine,h.reserve,hC,hh.eventually_lt_const hk,
    he.eventually_lt_const hk,(h.forward.grows i).eventually_gt_atTop 0] with x hl hw' hv hc hr hC hh he ht
  have hD := pow_pos ht (d+1)
  have hy : 0 < (U.side i A q x).re := _h15345_side_survives hD (Real.exp_pos _) hr hC hh
  have hz : |(U.path i x).im| < Real.pi/2 := by
    have hθ := (cos_right_angle (abs_nonneg _) hv).2
    rw [Real.cos_abs] at hθ
    have hd : ‖U.path i x - P.path i x‖ < Real.cos (P.path i x).im := by
      apply lt_of_mul_lt_mul_left _ hD.le
      exact he.trans_le (hc.trans_eq (mul_comm _ _))
    have ht : |(U.path i x).im-(P.path i x).im| ≤ ‖U.path i x-P.path i x‖ :=
      Complex.abs_im_le_norm (U.path i x-P.path i x)
    linarith [abs_sub_abs_le_abs_sub (U.path i x).im (P.path i x).im]
  exact ⟨⟨⟨hl,hw'.le,hz.le⟩,hy.le⟩,hz,hy,hw'⟩
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Nearby
section -- module Hilbert16.Flags.Zone.Preserved
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
public def heightPow (P : L.TargetFamily m B (Y := Y)) (d : ℕ) (x : β) := |(P.place x).im|^(d+3)
namespace MotionGap
lemma reindex (h : P.MotionGap U δ) {π : γ → β} (hπ : Tendsto π s m) :
    (P.reindex hπ).MotionGap (U.reindex hπ) (δ ∘ π) :=
  ⟨congrArg (· ∘ π) h.anchor,h.place.comp_tendsto hπ,
    fun i hi => (h.target i hi).comp_tendsto hπ,fun i hi => (h.center i hi).comp_tendsto hπ⟩
lemma flip (h : P.MotionGap U δ) {δ' : β → ℝ} (he : δ =O[m] δ') : U.MotionGap P δ' := by
  refine ⟨h.anchor.symm,?_,fun i hi => ?_,fun i hi => ?_⟩
  · exact (h.place.neg_left.trans he).congr_left fun _ => neg_sub _ _
  · exact ((h.target i hi).neg_left.trans he).congr_left fun _ => neg_sub _ _
  exact ((h.center i hi).neg_left.trans he).congr_left fun _ => neg_sub _ _
variable (h : P.MotionGap U (P.heightPow d)) (hv : Tendsto (fun x => (P.place x).im) m (𝓝 0))
include h hv
lemma small : Tendsto (fun x => (U.place x).im) m (𝓝 0) := by
  have hd : Tendsto (P.heightPow d) m (𝓝 0) := by
    unfold heightPow
    simpa only [abs_zero,zero_pow (by omega : d+3 ≠ 0)] using hv.abs.pow (d+3)
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (h.place.trans_tendsto hd)
  simpa only [comp_apply,Pi.sub_apply,Complex.sub_im,Complex.zero_im,zero_add,sub_add_cancel] using ht.add hv
lemma symm : U.MotionGap P (U.heightPow d) := by
  obtain ⟨C,hC⟩ := h.place.bound
  have hu := (hv.abs.pow (d+2)).const_mul C
  simp only [abs_zero,zero_pow (by omega : d+2 ≠ 0),mul_zero] at hu
  have hh : (fun x => |(P.place x).im|) =O[m] (fun x => |(U.place x).im|) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hC,hu.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with x hx hu
    rw [Pi.sub_apply,heightPow,Real.norm_of_nonneg (by positivity),show d+3=(d+2)+1 by omega,pow_succ,← mul_assoc] at hx
    have ht := (Complex.abs_im_le_norm (U.place x-P.place x)).trans hx
    rw [Complex.sub_im,abs_sub_comm] at ht
    simp only [Real.norm_eq_abs,abs_abs]
    linarith [abs_sub_abs_le_abs_sub (P.place x).im (U.place x).im,
      mul_le_mul_of_nonneg_right hu (abs_nonneg (P.place x).im)]
  exact h.flip (hh.pow (d+3))
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K J : Set Y} (S : P.Attains bg K) (T : U.Attains bg J)
include S T
theorem move_core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  have hw := hc.mono fun _ hx => hx.1.2.1
  exact h.core S T ht he ((S.forward_bounds hw).height_loss hw hv d) hc
theorem carry_core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε) (i : Fin (n+1)) :
    ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε →
      U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  let D := {x | P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε}
  have hi : Tendsto id (m ⊓ 𝓟 D) m := tendsto_id.mono_left inf_le_left
  have hh : (P.reindex hi).MotionGap (U.reindex hi) ((P.reindex hi).heightPow d) := h.reindex hi
  refine eventually_inf_principal.mp (hh.move_core (hv.comp hi) (S.reindex hi) (T.reindex hi) ht he (i:=i) ?_)
  exact eventually_inf_principal.mpr (.of_forall fun _ hx => hx)
theorem active {e e' : ℝ} (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ e) (he' : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in m,U.place x ∈ L.targetActive (U.anchor x) (U.background x) A B q i e' := by
  have hf := S.zone_bounds hA hp hq hd (hc.mono fun _ hh => hh.1)
  have hz := hf.moving_zone (by linarith) hq h S T (hf.height_loss hv)
  have hr := eventually_all.mpr ((h.symm hv).carry_core (h.small hv) T S he he')
  filter_upwards [hz,hc,hr] with x hz hc hr
  exact ⟨hz.1,fun j hj hh => hc.2 j hj (hr j hh)⟩
end MotionGap
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Preserved
section -- module Hilbert16.Flags.Zone.Padded
noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
public def backOne (P : L.TargetFamily m B (Y:=Y)) : L.TargetFamily m (B+1) (Y:=Y) :=
  ⟨P.anchor,P.place,P.far,P.lower.mono (fun _ h => by linarith),P.background,P.ord⟩
public def Attains.backOne [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
    (S : P.Attains bg K) : P.backOne.Attains bg K :=
  ⟨S.test,S.line,S.real,S.control,S.margin,S.matchAt⟩
lemma back_active {e : ℝ} {z : ℂ} {a : α} {b : Fin (n+1) → ℂ → ℂ}
    (h : z ∈ L.targetActive a b A B p i e) : z ∈ L.targetActive a b A (B+1) p i e := by
  have ht : -B ≤ z.re := h.1.1.1
  exact ⟨⟨⟨by linarith,h.1.1.2⟩,h.1.2⟩,fun j hj hu => h.2 j hj ⟨⟨ht,hu.1.2⟩,hu.2⟩⟩
variable {ι : Type} [Fintype ι] [l.NeBot] {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {V : L.TargetFamily s (B+1) (Y:=ι → ℂ)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {K J : Set (ι → ℂ)}
  {π : γ → β} (hπ : Tendsto π s m)
  (S : P.Attains bg K) (T : V.Attains bg J)
  (h : (P.backOne.reindex hπ).MotionGap V ((P.backOne.reindex hπ).heightPow d))
  (hv : Tendsto (fun x => (P.place x).im) m (𝓝 0))
include hπ S T h hv
theorem MotionGap.carry_back {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε) (i : Fin (n+1)) :
    ∀ᶠ x in s,P.place (π x) ∈ L.targetCore (P.anchor (π x)) (P.background (π x)) B i ε →
      V.place x ∈ L.targetCore (V.anchor x) (V.background x) (B+1) i t := by
  filter_upwards [h.carry_core (hv.comp hπ) (S.backOne.reindex hπ) T ht he i] with x hx hu
  have hb : -B ≤ (P.place (π x)).re := hu.1.1
  apply hx
  exact ⟨⟨show -(B+1) ≤ (P.place (π x)).re by linarith,hu.1.2⟩,hu.2⟩
theorem MotionGap.part {t : Filter γ} (ht : t ≤ s) {e e' : ℝ}
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ e) (he' : e < e')
    (h₀ : Tendsto π t (P.part A p i e)) : t ≤ V.part A q i e' := by
  have hu : Tendsto id t s := tendsto_id.mono_left ht
  let X := (P.backOne.reindex hπ).reindex hu
  have hx : X.MotionGap (V.reindex hu) (X.heightPow d) := h.reindex hu
  refine le_inf ht (le_principal_iff.mpr (hx.active ((hv.comp hπ).comp hu)
    ((S.backOne.reindex hπ).reindex hu) (T.reindex hu) hA hp hq hd he he' ?_))
  exact h₀.eventually (part_here.mono fun _ h => back_active h)
end Hilbert16.Flags.Layout.TargetFamily
end
end -- module Hilbert16.Flags.Zone.Padded
section -- module Hilbert16.Flags.Zone.Provision
noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {v r : β → ℝ} {d k : ℕ} {i j : Fin (n+1)} {R : ℝ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (hr : Tendsto r m (𝓝 0))
include hg hs hp hi ha hb hv hr
lemma Data.provision_disc (hj : L.dep j) :
    ∀ᶠ x in m, ∀ u ∈ closedBall ((P.atHeight v) x) (r x), ∀ t ∈ closedBall ((P.atHeight v) x) (r x),
      ‖bg j ((P.provision bg w F φ d) x u) - bg j ((P.provision bg w F φ d) x t)‖ ≤ ‖u-t‖ := by
  let S := ha.disc hb v hr
  obtain ⟨hS,hB⟩ := ha.in_disc hb v hr
  have ht : Tendsto (im ∘ (P.atHeight v)) m (𝓝 0) := by simpa only [comp_def,atHeight,point_im] using hv
  have hq := hS.provision_bg hg hs hp hi (surround.height hr ht) hB 1 d hj
  have h₀ : ∀ᶠ a in surround m (P.atHeight v) r,
      DifferentiableAt ℝ (bg j ∘ (P.provision bg w F φ d) a.1) a.2 ∧ ‖fderiv ℝ (bg j ∘ (P.provision bg w F φ d) a.1) a.2‖ ≤ 1 := by
    filter_upwards [hq.smooth,(hq.jets 1 one_pos le_rfl).eventually_le_const one_pos] with a hx hq
    change ContDiffAt ℝ 1 (bg j ∘ (P.provision bg w F φ d) a.1) (Flags.point a.2.re a.2.im) at hx
    change ‖iteratedFDeriv ℝ 1 (bg j ∘ (P.provision bg w F φ d) a.1) (Flags.point a.2.re a.2.im)‖ ≤ 1 at hq
    rw [point_re_im] at hx hq
    rw [norm_iteratedFDeriv_one] at hq
    exact ⟨hx.differentiableAt one_ne_zero,hq⟩
  filter_upwards [surround.every.mp h₀] with x hx u hu t ht
  have he := (convex_closedBall ((P.atHeight v) x) (r x)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun a ha => (hx a ha).1) (fun a ha => (hx a ha).2) ht hu
  simpa only [comp_apply,one_mul] using he
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.Zone.Provision
section -- module Hilbert16.Flags.Zone.ArcChange
noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {v r : β → ℝ} {d k : ℕ} {i j : Fin (n+1)} {R : ℝ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (hr : Tendsto r m (𝓝 0))
private lemma real_dist (a b : ℂ) : dist (a.re:ℂ) (b.re:ℂ) ≤ dist a b := by
  simp only [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact abs_re_le_norm (a-b)
private lemma real_close {u t : ℂ} {s : ℝ} (h : dist u t ≤ s) :
    (u.re:ℂ) ∈ closedBall t (|t.im|+s) := by
  refine (dist_triangle _ (t.re:ℂ) _).trans ?_
  have ht : dist (t.re:ℂ) t = |t.im| := by
    rw [dist_comm,dist_eq_norm,DiscEstimate.vertical_norm]
  linarith [real_dist u t]
include hg hs hp hi ha hb hv hr
lemma Data.provision_flip (hj : L.dep j) :
    ∀ᶠ a in surround m (P.atHeight v) r,
      ‖bg j ((P.provision bg w F φ d) a.1 a.2) - bg j ((P.provision bg w F φ d) a.1 ((P.atHeight v) a.1))‖ ≤ r a.1 ∧
      ‖bg j ((P.provision bg w F φ d) a.1 a.2.re) - bg j ((P.provision bg w F φ d) a.1 ((P.atHeight v) a.1).re)‖ ≤ r a.1 := by
  have hr' : Tendsto (fun x => |((P.atHeight v) x).im|+r x) m (𝓝 0) := by
    simpa only [atHeight,point_im,abs_zero,zero_add] using hv.abs.add hr
  have ht := ha.provision_disc (d:=d) hg hs hp hi hb hv hr' hj
  refine surround.every.mpr ?_
  filter_upwards [ht] with x hx w hw
  have hh := dist_nonneg.trans hw
  have hu : dist w ((P.atHeight v) x) ≤ |((P.atHeight v) x).im|+r x := hw.trans (le_add_of_nonneg_left (abs_nonneg _))
  have he := hx _ hu _ (mem_closedBall_self (add_nonneg (abs_nonneg _) hh))
  have hf := hx _ (real_close hw) _ (real_close (by rw [dist_self];exact hh : dist ((P.atHeight v) x) ((P.atHeight v) x) ≤ r x))
  rw [← dist_eq_norm w] at he
  rw [← dist_eq_norm (w.re:ℂ)] at hf
  exact ⟨he.trans hw,hf.trans ((real_dist _ _).trans hw)⟩
theorem Data.provision_gap (hR : ∀ᶠ x in m,r x ≤ R*|v x|^(k+3)) :
    ((TargetFamily.reindex (TargetFamily.backOne (P.scene bg (P.provision bg w F φ d) v)) (surround.base (z:=(P.atHeight v)) (r:=r)))).MotionGap (scene (ha.disc hb v hr) bg ((P.provision bg w F φ d) ∘ Prod.fst) (im ∘ Prod.snd)) (((TargetFamily.reindex (TargetFamily.backOne (P.scene bg (P.provision bg w F φ d) v)) (surround.base (z:=(P.atHeight v)) (r:=r)))).heightPow k) := by
  have he : ((scene (ha.disc hb v hr) bg ((P.provision bg w F φ d) ∘ Prod.fst) (im ∘ Prod.snd))).place = Prod.snd := ha.disc_place hb v hr
  have ht : ∀ᶠ a in surround m (P.atHeight v) r,r a.1 ≤ R * ‖((TargetFamily.reindex (TargetFamily.backOne (P.scene bg (P.provision bg w F φ d) v)) (surround.base (z:=(P.atHeight v)) (r:=r)))).heightPow k a‖ := by
    filter_upwards [surround.base.eventually hR] with a ha
    change r a.1 ≤ R*‖|(P.atHeight v a.1).im|^(k+3)‖
    rwa [atHeight,point_im,Real.norm_of_nonneg (by positivity)]
  refine ⟨rfl,IsBigO.of_bound R ?_,fun j hj => IsBigO.of_bound R ?_,fun j hj => IsBigO.of_bound R ?_⟩
  · filter_upwards [surround.here,ht] with a hu hv
    rw [Pi.sub_apply,he,← dist_eq_norm]
    exact hu.trans hv
  · filter_upwards [ha.provision_flip (d:=d) hg hs hp hi hb hv hr hj,ht] with a hu hv
    rw [he]
    exact hu.1.trans hv
  filter_upwards [ha.provision_flip (d:=d) hg hs hp hi hb hv hr hj,ht] with a hu hv
  rw [he]
  exact hu.2.trans hv
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.Zone.ArcChange
section -- module Hilbert16.Flags.Zone.ArcDiscs
noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {v r : β → ℝ} {d k : ℕ} {i j : Fin (n+1)} {R : ℝ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (hr : Tendsto r m (𝓝 0))
include hg hs hp hi ha hb hv
lemma Data.provision_attains (hd : 0 < d) : Nonempty (((P.scene bg (P.provision bg w F φ d) v)).Attains bg univ) := by
  obtain ⟨⟨H,C,ht,hH⟩,_⟩ := ha.regionsAt hg hs hp hi hb hv d hd
  exact hH.attains ht hg hs univ_mem
include hr
lemma Data.disc_attains (hd : 0 < d) : Nonempty (((scene (ha.disc hb v hr) bg ((P.provision bg w F φ d) ∘ Prod.fst) (im ∘ Prod.snd))).Attains bg univ) := by
  obtain ⟨ht,hu⟩ := ha.in_disc hb v hr
  have he : Tendsto (im ∘ (P.atHeight v)) m (𝓝 0) := by simpa only [comp_def,atHeight,point_im] using hv
  exact ht.provision_attains hg hs hp hi hu (surround.height hr he) hd
variable {A p q ε η : ℝ} (hd : 0 < d) (hR : ∀ᶠ x in m,r x ≤ R*|v x|^(k+3))
include hd hR
theorem Data.surround_active (hA : 0 ≤ A) (hp' : 2 ≤ p) (hq : p < q) (hk : p ≤ (k:ℝ))
    (he : 0 ≤ ε) (he' : ε < η) (i : Fin (n+1)) :
    surround (((P.scene bg (P.provision bg w F φ d) v)).part A p i ε) (P.atHeight v) r ≤ ((scene (ha.disc hb v hr) bg ((P.provision bg w F φ d) ∘ Prod.fst) (im ∘ Prod.snd))).part A q i η := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp hi hb hv hd
  obtain ⟨T⟩ := ha.disc_attains hg hs hp hi hb hv hr hd
  have hg' := ha.provision_gap (d:=d) hg hs hp hi hb hv hr hR
  have ht : Tendsto (fun x => (((P.scene bg (P.provision bg w F φ d) v)).place x).im) m (𝓝 0) := by
    simpa only [scene,atHeight,point_im] using hv
  exact hg'.part surround.base S T ht (surround.mono_base TargetFamily.part_le) hA hp' hq hk he he' surround.base
theorem Data.surround_core (he : 0 ≤ ε) (he' : ε < η) (i : Fin (n+1)) :
    ∀ᶠ a in surround m (P.atHeight v) r,(P.atHeight v) a.1 ∈ L.targetCore (P.a a.1) (((P.scene bg (P.provision bg w F φ d) v)).background a.1) B i η →
      a.2 ∈ L.targetCore (P.a a.1) (((P.scene bg (P.provision bg w F φ d) v)).background a.1) (B+1) i ε := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp hi hb hv hd
  obtain ⟨T⟩ := ha.disc_attains hg hs hp hi hb hv hr hd
  have hg' := ha.provision_gap (d:=d) hg hs hp hi hb hv hr hR
  have ht : Tendsto (fun x => (((P.scene bg (P.provision bg w F φ d) v)).place x).im) m (𝓝 0) := by
    simpa only [scene,atHeight,point_im] using hv
  have hu := hg'.carry_back surround.base S T ht he he' i
  rw [show ((scene (ha.disc hb v hr) bg ((P.provision bg w F φ d) ∘ Prod.fst) (im ∘ Prod.snd))).place = Prod.snd from ha.disc_place hb v hr] at hu
  exact hu
omit hr hR in
theorem Data.thick_provision (hA : 0 ≤ A) (hp' : 2 ≤ p) (hk : p ≤ (k:ℝ))
    (he : 0 ≤ ε) (he' : ε < η) (i : Fin (n+1)) :
    ∀ᶠ x in ((P.scene bg (P.provision bg w F φ d) v)).part A p i ε,∀ t,dist t ((P.atHeight v) x) ≤ |v x|^(k+3) →
      t ∈ L.targetActive (P.a x) (fun j => bg j ∘ (P.provision bg w F φ d) x) A (B+1) (p+1) i η := by
  have hr : Tendsto (fun x => |v x|^(k+3)) m (𝓝 0) := by
    simpa only [abs_zero,zero_pow (by omega : k+3 ≠ 0)] using hv.abs.pow (k+3)
  have hx := ha.surround_active (R:=1) hg hs hp hi hb hv hr hd (.of_forall fun _ => (one_mul _).ge)
    hA hp' (lt_add_one _) hk he he' i
  have ht := TargetFamily.part_here.filter_mono hx
  rw [show (scene (ha.disc hb v hr) bg ((P.provision bg w F φ d) ∘ Prod.fst) (im ∘ Prod.snd)).place = Prod.snd
    from ha.disc_place hb v hr] at ht
  exact surround.every.mp ht
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.Zone.ArcDiscs
section -- module Hilbert16.Flags.LayerEcho
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
public def echoShift (x : β) (t : ℂ) :=
  if t.im = 0 then seed (P.equation bg w U.root φ x) d t else P.layerShift bg w φ U i d x t
public def echo := P.scene bg (fun x => prolong (φ x) (lift w) (P.echoShift bg w φ U i d x)) v
lemma echo_seam (x : β) (j : Fin (n+1)) : (P.echo bg w φ U i d v).background x j ∘ ofReal =
    (P.scene bg (P.provision bg w U.root φ d) v).background x j ∘ ofReal := by
  funext t
  simp only [comp_apply,echo,scene,prolong,echoShift,ofReal_im,ite_true,provision]
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
include hg hs hp hi ha hb hv hM hA h₂ hd hf
theorem Data.echo_same : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    ((fun j => P.echoShift bg w φ U j (d+2))) i x ((P.atHeight v) x) = (P.layerShift bg w φ U) i (d+2) x ((P.atHeight v) x) ∧ (((fun j => P.echo bg w φ U j (d+2) v)) i).point x = (((fun j => P.scene bg (P.layer bg w φ U j (d+2)) v)) i).point x := by
  filter_upwards [ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i] with δ hh
  filter_upwards [hh] with x hh
  have he : ((fun j => P.echoShift bg w φ U j (d+2))) i x ((P.atHeight v) x) = (P.layerShift bg w φ U) i (d+2) x ((P.atHeight v) x) := by
    simp only [echoShift]
    split
    · rename_i h₀
      have hr : (TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x = 0 := by simp only [TargetFamily.discSize,scene,h₀,abs_zero,zero_pow (by omega : d+3 ≠ 0)]
      have hD : (P.adjustment bg w φ U) i (d+2) x ((P.atHeight v) x) = 0 := norm_le_zero_iff.mp (hh.1.trans_eq hr)
      rw [layerShift,hD,add_zero]
    rfl
  exact ⟨he,P.scene_layer bg w φ U i (d+2) v (((fun j => P.echoShift bg w φ U j (d+2))) i) x he⟩
theorem Data.echo_sample : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ((((fun j => P.echo bg w φ U j (d+2) v)) i).reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) m))) δ)).Sampling bg y d ∧ (((P.scene bg (P.provision bg w U.root φ (d+2)) v)).reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) m))) δ)).Shift ((((fun j => P.echo bg w φ U j (d+2) v)) i).reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) m))) δ)) d := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < (d:ℝ) by linarith)
  obtain ⟨⟨Q,C,hq,ht⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have hX : ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).Sampling bg y d := ⟨_,_,hq.drop.drop,(ht.drop (by omega)).drop hd'⟩
  filter_upwards [ha.all_layers hg hs hp hi hb hv hM hA h₂ hd hf i,
    ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ he hh
  refine (hX.reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) m))) δ)).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl)
    (.of_forall fun x j _ => (P.echo_seam bg w φ U i (d+2) v x j).eventuallyEq) (IsBigO.of_bound ‖lift w‖ ?_)
  filter_upwards [he,hh] with x he hh
  change ‖(φ x ((P.atHeight v) x) + ((fun j => P.echoShift bg w φ U j (d+2))) i x ((P.atHeight v) x) • lift w) - (φ x ((P.atHeight v) x) + ((fun x => seed ((P.equation bg w U.root φ) x) (d+2))) x ((P.atHeight v) x) • lift w)‖ ≤ ‖lift w‖ * ‖(TargetFamily.discSize (P.scene bg (P.provision bg w U.root φ (d+2)) v) (d+3)) x‖
  dsimp only
  rw [hh.1,add_sub_add_left_eq_sub,← sub_smul,layerShift,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by unfold TargetFamily.discSize;positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left he.1 (norm_nonneg _)
theorem Data.echo_cost : ∀ᶠ δ in 𝓝[>] (0:ℝ), (((fun j => P.echo bg w φ U j (d+2) v)) i).CoordinateBudget ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) i ∧ (((fun j => P.echo bg w φ U j (d+2) v)) i).EarlierCost ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) i ∧
    Tendsto (((fun j => P.echo bg w φ U j (d+2) v)) i).ord ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (𝓝 (lift y)) ∧
    Tendsto (fun x => ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).speed i x*‖(((fun j => P.echo bg w φ U j (d+2) v)) i).path i x - ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).path i x‖) ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (𝓝 0) ∧
    (((fun j => P.echo bg w φ U j (d+2) v)) i).speed i =ᶠ[(TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ] ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).speed i := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  filter_upwards [ha.echo_sample hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ h
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := h
  have ht : ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,(P.atHeight v) x ∈ L.targetZone (P.a x) ((TargetFamily.background (P.scene bg (P.provision bg w U.root φ (d+2)) v)) x) A B p i := TargetFamily.part_here.mono fun _ h => h.1
  have hS := S.reindex (((fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id ((TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) m))) δ)
  have hy := (hU.zone hS hp.outer.pos h₂ (lt_add_one _) (by linarith : p ≤ (d:ℝ)) ht).mono fun _ h => h.1
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy
  refine ⟨⟨hb.large,hb.growth⟩,hQ.earlier_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy,?_,?_,hU.speed i⟩
  · exact hq.target_limit.congr' hQ.target
  exact hU.cost hS (i:=i) (ht.mono fun _ h => h.1.2.1)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerEcho
section -- module Hilbert16.Flags.LayerDamping
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
public def defectSize (N : ℕ) (F : ℂ → ℂ) (t : ℂ) := ∑ j ∈ Finset.range (N+1),‖iteratedFDeriv ℝ j (CauchyGreen.dbar F) t‖
lemma defectSize_holo {F : ℂ → ℂ} {t : ℂ} (h : AnalyticAt ℂ F t) (N : ℕ) : defectSize N F t = 0 := by
  simp [defectSize,DiscEstimate.no_defect h]
lemma defectSize_le {F : ℂ → ℂ} {t : ℂ} {N k : ℕ} (h : k ≤ N) :
    ‖iteratedFDeriv ℝ k (CauchyGreen.dbar F) t‖ ≤ defectSize N F t :=
  Finset.single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j (CauchyGreen.dbar F) t‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
lemma defectSize_one (F : ℂ → ℂ) (t : ℂ) : defectSize 1 F t = CauchyGreen.jetNorm (CauchyGreen.dbar F) t := by
  simp [defectSize,Finset.sum_range_succ,CauchyGreen.jetNorm]
end Hilbert16.Flags
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
open Expansion
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
theorem Data.echo_damping : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,
    (∃ t>0,∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,L.JetDamped i ((((fun j => P.echo bg w φ U j (d+2) v)) i).point x) t (defectSize N (((fun j => (P.layerShift bg w φ U) j (d+2))) i x) ((P.atHeight v) x))) ∧
    ∀ C : ℝ,0 ≤ C → ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,defectSize N (((fun j => (P.layerShift bg w φ U) j (d+2))) i x) ((P.atHeight v) x) ≤ Real.exp (-C*height i ((((fun j => P.echo bg w φ U j (d+2) v)) i).point x)) := by
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · refine .of_forall fun δ N => ?_
    have he := (ha.last_layer hg hs hp hi hb hv h₂ hd δ).mono fun _ h => defectSize_holo h.2 N
    refine ⟨⟨1,one_pos,?_⟩,fun C _ => he.mono fun _ h => h.trans_le (Real.exp_pos _).le⟩
    filter_upwards [he] with x he
    rw [he]
    exact .zero
  obtain ⟨S,hS⟩ := hf _ hj
  have hd' : p ≤ (d:ℝ) := by linarith
  filter_upwards [ha.layer_exposure hg hs hp hi hb hv hM hA h₂ hd' hj hS,
    ha.layer_jets hg hs hp hi hb hv hM hA h₂ hd' hj hS,ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hE hD ht N
  obtain ⟨_,t,hs,hh⟩ := hD.2 N
  let Y := fun x => L.aroundPoint bg (lift w) (P.a x) (φ x) ((P.atHeight v) x,((fun j => (P.layerShift bg w φ U) j (d+2))) i x ((P.atHeight v) x))
  have hY : (((fun j => P.echo bg w φ U j (d+2) v)) i).point =ᶠ[(TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ] Y := by
    filter_upwards [ht] with x ht
    rw [ht.2,scene_input,input,P.layer_eq]
    rfl
  refine ⟨⟨t,hs,?_⟩,fun C hC => ?_⟩
  · filter_upwards [hh,hY] with x hh he
    rw [he];exact hh
  filter_upwards [hh,hY,(hE.1 0).site.costs t hs C] with x hh he hK
  rw [he]
  refine (hh.exponential hK).trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hC)
  change ((Y x).1 i).re ≤ 1+((Y x).1 i).re+costHeight i ((P.atHeight v) x)
  have hcost : 0 ≤ costHeight i ((P.atHeight v) x) := by
    rw [costHeight,if_neg hj.ne]
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  linarith
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.LayerDamping
section -- module Hilbert16.Flags.OverlapCharge
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
open Expansion
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
include hG hj
theorem Data.echo_gap : ∃ t > 0,∀ᶠ δ in 𝓝[>] (0:ℝ),Expansion.Estimate ((TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) (height i ∘ (((fun j => P.echo bg w φ U j (d+2) v)) i).point)
    (fun x => ((fun j => (P.layerShift bg w φ U) j (d+2))) i x ((P.atHeight v) x) - ((fun j => (P.layerShift bg w φ U) j (d+2))) (prev i) x ((P.atHeight v) x)) t := by
  obtain ⟨t,ht,hh⟩ := ha.layer_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj
  refine ⟨t,ht,?_⟩
  filter_upwards [hh,ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hh he
  obtain ⟨C,hC⟩ := hh
  refine ⟨C,?_⟩
  filter_upwards [hC,he.filter_mono (show (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ from inf_le_left)] with x hx he
  rw [comp_apply,he.2,scene_trial]
  exact hx
theorem Data.echo_tiny : ∀ᶠ δ in 𝓝[>] (0:ℝ),(((fun j => P.echo bg w φ U j (d+2) v)) i).TinyMove (((fun j => P.echo bg w φ U j (d+2) v)) (prev i)) ((TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ) i := by
  obtain ⟨t,ht,hh⟩ := ha.echo_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj
  filter_upwards [hh,ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.echo_same hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i),
    ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i)] with δ hh h₁ h₂ h₃ h₄
  have ht₁ : (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ := inf_le_left
  have ht₂ : (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p (prev i) δ := inf_le_right
  obtain ⟨C,hC⟩ := hh
  refine scene_tiny hg (h₃.2.2.1.mono_left ht₁) (h₄.2.2.1.mono_left ht₂) ⟨t,ht,C,?_⟩
  filter_upwards [hC,h₁.filter_mono ht₁,h₂.filter_mono ht₂] with x hC h₁ h₂
  rw [h₁.1,h₂.1,norm_sub_rev]
  exact hC
theorem Data.lower_charge : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ t > (0:ℝ),∀ᶠ x in (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    defectSize N (((fun j => (P.layerShift bg w φ U) j (d+2))) (prev i) x) ((P.atHeight v) x) ≤ Real.exp (-t*(((fun j => P.echo bg w φ U j (d+2) v)) i).depthCost i x) := by
  filter_upwards [ha.echo_tiny hg hs hp hi hb hv hM hA h₂ hd hf hG hj,
    ha.echo_damping hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i),
    ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hh hD hC N
  have ht₁ : (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ := inf_le_left
  have ht₂ : (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p (prev i) δ := inf_le_right
  obtain ⟨t,ht,hD⟩ := (hD N).1
  obtain ⟨s,hs,hE⟩ := (hC.2.1.mono ht₁).charge hj (by positivity : 0 < t/8)
  refine ⟨s,hs,?_⟩
  filter_upwards [hh.covers (hC.1.mono ht₁),hD.filter_mono ht₂,hE] with x hx hh he
  exact he _ (hx.2.jet (prev_lt hj).le ht.le hh)
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.OverlapCharge
section -- module Hilbert16.Flags.EchoDepth
noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)
variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)
variable (v : β → ℝ) (A p : ℝ) (k : ℕ)
variable {P bg w F φ U i d k A p v} {V : Tree n (ι → ℂ) (n+1)}
  {c M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p+3 ≤ (d:ℝ))
variable (hf : ∀ i < Fin.last n,∃ S,L.RowFreezes bg y A i (U.centerRow i) S)
    (hk : p ≤ (k:ℝ))
open Expansion
variable (hG : L.FlankGaps bg (lift y) U A) (hj : i ≠ 0)
include hg hs hp hi ha hb hv hM hA h₂ hd hf
theorem Data.echo_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∀ᶠ x in (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    0 < (TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x ∧ (TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x/2 ≤ (((fun j => P.echo bg w φ U j (d+2) v)) i).depthCost i x ∧
    (u ≤ ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).depthTilt i x → u/4*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x ≤ height i ((((fun j => P.echo bg w φ U j (d+2) v)) i).point x)) := by
  obtain ⟨S⟩ := ha.provision_attains hg hs hp.outer.profile hi hb hv (by omega : 0 < d+2)
  filter_upwards [ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ h u hu
  have ht := (S.grows i).mono_left (show (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ m from TargetFamily.part_le)
  have hh := TargetFamily.shifted_depth ht h.2.2.2.2 h.2.2.2.1 (half_pos hu)
  filter_upwards [hh,h.2.2.2.2,ht.eventually_gt_atTop 0] with x hx he ht
  refine ⟨hx.1,hx.2.1,fun hb => ?_⟩
  have hp : u/2 ≤ (((fun j => P.echo bg w φ U j (d+2) v)) i).depthTilt i x := by linarith [(abs_le.mp hx.2.2.2).1]
  have hr : 0 < (((fun j => P.echo bg w φ U j (d+2) v)) i).speed i x := he.symm ▸ ht
  rw [TargetFamily.depth_height _ _ _ hr.ne']
  calc
    _ = ((TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x/2)*(u/2) := by ring
    _ ≤ _ := mul_le_mul hx.2.1 hp (half_pos hu).le ((half_pos hx.1).le.trans hx.2.1)
include hG hj
theorem Data.child_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ t > (0:ℝ),∀ᶠ x in (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    defectSize N (((fun j => (P.layerShift bg w φ U) j (d+2))) (prev i) x) ((P.atHeight v) x) ≤ Real.exp (-t*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := by
  filter_upwards [ha.echo_depth hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.lower_charge hg hs hp hi hb hv hM hA h₂ hd hf hG hj] with δ h hc N
  obtain ⟨t,ht,hc⟩ := hc N
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [hc,(h 1 one_pos).filter_mono (show (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ from inf_le_left)] with x hc hh
  exact hc.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh.2.1 ht.le]))
theorem Data.overlap_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∀ N,∃ k > (0:ℝ),∀ᶠ x in (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ,
    u ≤ ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).depthTilt i x → DiscEstimate.DiscData N (((fun j => (P.layerShift bg w φ U) j (d+2))) i x-((fun j => (P.layerShift bg w φ U) j (d+2))) (prev i) x) ((P.atHeight v) x) (2*Real.exp (-k*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x)) := by
  obtain ⟨t,ht,hgap⟩ := ha.echo_gap hg hs hp hi hb hv hM hA h₂ hd hf hG hj
  have ht' := half_pos ht
  filter_upwards [hgap,ha.echo_cost hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.echo_damping hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd hf (i:=i),
    ha.layer_defects hg hs hp hi hb hv hM hA h₂ hd hf (i:=prev i),
    ha.child_depth hg hs hp hi hb hv hM hA h₂ hd hf hG hj,
    ha.echo_depth hg hs hp hi hb hv hM hA h₂ hd hf (i:=i)] with δ hgap hc he hp hj hs hd u hu N
  obtain ⟨s,hs,hS⟩ := hs N
  let k := min (t/2*(u/4)) s
  refine ⟨k,lt_min (by positivity) hs,?_⟩
  have h₁ : (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ (TargetFamily.part (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ := inf_le_left
  have h₂ : (TargetFamily.overlap (P.scene bg (P.provision bg w U.root φ (d+2)) v) A p i) δ ≤ ((P.scene bg (P.provision bg w U.root φ (d+2)) v)).part A p (prev i) δ := inf_le_right
  filter_upwards [hgap.absorb ((hc.1.large i le_rfl).mono_left h₁) (half_lt_self ht),
    (hd u hu).filter_mono h₁,((he N).2 (t/2) ht'.le).filter_mono h₁,hS,
    (hp N 0).filter_mono h₁,(hj N 0).filter_mono h₂] with x hgap hd hp hj h₁ h₂ hx
  have hmain : Real.exp (-(t/2)*height i ((((fun j => P.echo bg w φ U j (d+2) v)) i).point x)) ≤ Real.exp (-k*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.1.le).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hd.2.2 hx) ht'.le))
  have hnext : Real.exp (-s*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) ≤ Real.exp (-k*(TargetFamily.depthCost (P.scene bg (P.provision bg w U.root φ (d+2)) v) i) x) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hd.1.le)
  rw [two_mul]
  refine DiscEstimate.difference h₁.1 h₂.1 ((hgap.trans hmain).trans (le_add_of_nonneg_right (Real.exp_pos _).le)) ?_
  exact fun j hj' => add_le_add ((defectSize_le hj').trans (hp.trans hmain)) ((defectSize_le hj').trans (hj.trans hnext))
end Hilbert16.Flags.Layout.ArcCenters
end
end -- module Hilbert16.Flags.EchoDepth
section -- module Hilbert16.Flags.StageBlend
noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {n : ℕ} (χ : Fin (n+1) → ℂ → ℝ) (s : Fin (n+1) → ℂ → ℂ) (h : ℂ → ℂ)
  (u : ℕ) (i : Fin (n+1)) {z : ℂ}
public def mixture (a : ℂ → ℝ) (f g : ℂ → ℂ) (t : ℂ) := g t + a t • (f t-g t)
public def stageBlend : ℕ → ℂ → ℂ
  | 0 => h
  | k+1 => if hk : k < n+1 then
    if k < u then s ⟨k,hk⟩ else mixture (χ ⟨k,hk⟩) (s ⟨k,hk⟩) (stageBlend k)
    else stageBlend k
public def fullBlend := stageBlend χ s h u (n+1)
public def lowerField (s : Fin (n+1) → ℂ → ℂ) (h : ℂ → ℂ) (i : Fin (n+1)) :=
  if i = 0 then h else s (prev i)
lemma stageBlend_next (hi : u ≤ i.val) :
    stageBlend χ s h u (i.val+1) = mixture (χ i) (s i) (stageBlend χ s h u i.val) := by
  rw [stageBlend,dif_pos i.isLt,if_neg hi.not_gt]
lemma stageBlend_end (hi : i.val < u) :
    stageBlend χ s h u (i.val+1) = s i := by
  rw [stageBlend,dif_pos i.isLt,if_pos hi]
lemma stageBlend_one (hi : χ i =ᶠ[𝓝 z] 1) : stageBlend χ s h u (i.val+1) =ᶠ[𝓝 z] s i := by
  rcases lt_or_ge i.val u with ht|ht
  · rw [stageBlend_end _ _ _ _ _ ht]
  rw [stageBlend_next _ _ _ _ _ ht]
  filter_upwards [hi] with w hw
  simp only [mixture,hw,Pi.one_apply,one_smul];abel
lemma stageBlend_zero (hi : u ≤ i.val) (hχ : χ i =ᶠ[𝓝 z] 0) :
    stageBlend χ s h u (i.val+1) =ᶠ[𝓝 z] stageBlend χ s h u i.val := by
  rw [stageBlend_next _ _ _ _ _ hi]
  filter_upwards [hχ] with w hw
  simp only [mixture,hw,Pi.zero_apply,zero_smul,add_zero]
lemma fullBlend_stop {k : ℕ} (hk : u ≤ k) (hk' : k ≤ n+1)
    (hs : ∀ j,k ≤ j.val → χ j =ᶠ[𝓝 z] 0) :
    fullBlend χ s h u =ᶠ[𝓝 z] stageBlend χ s h u k := by
  have hh (t : ℕ) (ht : k ≤ t) : t ≤ n+1 → stageBlend χ s h u t =ᶠ[𝓝 z] stageBlend χ s h u k := by
    induction t,ht using Nat.le_induction with
    | base => exact fun _ => .rfl
    | succ t ht ih =>
      intro hu
      let j : Fin (n+1) := ⟨t,by omega⟩
      exact (stageBlend_zero χ s h u j (hk.trans ht) (hs j ht)).trans (ih (by omega))
  exact hh _ hk' le_rfl
variable {χ i}
public def Highest (χ : Fin (n+1) → ℂ → ℝ) (z : ℂ) (i : Fin (n+1)) :=
  ¬ χ i =ᶠ[𝓝 z] 0 ∧ ∀ j,i < j → χ j =ᶠ[𝓝 z] 0
lemma highest_cases (χ : Fin (n+1) → ℂ → ℝ) (z : ℂ) :
    (∀ i,χ i =ᶠ[𝓝 z] 0) ∨ ∃ i,Highest χ z i := by
  classical
  let t := Finset.univ.filter fun i => ¬χ i =ᶠ[𝓝 z] 0
  by_cases ht : t.Nonempty
  · refine Or.inr ⟨t.max' ht,(Finset.mem_filter.mp (Finset.max'_mem t ht)).2,fun j hj => ?_⟩
    by_contra h
    exact hj.not_ge (Finset.le_max' t _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  exact Or.inl fun i => by_contra fun he => ht ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
lemma fullBlend_own (hs : ∀ j,i < j → χ j =ᶠ[𝓝 z] 0) :
    fullBlend χ s h (i.val+1) =ᶠ[𝓝 z] s i := by
  have hh := fullBlend_stop χ s h (i.val+1) le_rfl i.isLt hs
  rwa [stageBlend_end _ _ _ _ _ (Nat.lt_succ_self i.val)] at hh
lemma Highest.inner (hg : Highest χ z i) (ha : u ≤ i.val+1) (hi : χ i =ᶠ[𝓝 z] 1) :
    fullBlend χ s h u =ᶠ[𝓝 z] s i :=
  (fullBlend_stop χ s h u ha i.isLt hg.2).trans (stageBlend_one _ _ _ _ _ hi)
lemma Highest.between (hg : Highest χ z i) (ha : u ≤ i.val) (hl : i ≠ 0 → χ (prev i) =ᶠ[𝓝 z] 1) :
    fullBlend χ s h u =ᶠ[𝓝 z] mixture (χ i) (s i) (lowerField s h i) := by
  have ht := fullBlend_stop χ s h u (ha.trans (Nat.le_succ _)) i.isLt hg.2
  rw [stageBlend_next _ _ _ _ _ ha] at ht
  have hv : stageBlend χ s h u i.val =ᶠ[𝓝 z] lowerField s h i := by
    by_cases he : i=0
    · rw [he,Fin.val_zero,stageBlend,lowerField,if_pos rfl]
    have hi : 0 < i.val := Fin.pos_iff_ne_zero.mpr he
    rw [show i.val = (prev i).val+1 by change _ = (i.val-1)+1;omega,lowerField,if_neg he]
    exact stageBlend_one _ _ _ _ _ (hl he)
  filter_upwards [ht,hv] with w ht hv
  rw [ht,mixture,mixture,hv]
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.StageBlend
section -- module Hilbert16.Flags.Drifting.Cap
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.CauchyGreen
variable {T δ : ℝ} {z : ℂ} {k l : ℕ} {f g : ℂ → ℂ}
public structure JetCap (T δ : ℝ) (z : ℂ) (k : ℕ) (f : ℂ → ℂ) : Prop where
  smooth : ContDiffAt ℝ 2 f z
  regular : jetNorm f z ≤ T^k
  error : jetNorm (dbar f) z ≤ T^k * δ
namespace JetCap
variable (hT : 2 ≤ T) (hd : 0 ≤ δ)
include hT hd
lemma mono (hf : JetCap T δ z k f) (hk : k ≤ l) : JetCap T δ z l f := by
  have he := pow_le_pow_right₀ (show 1 ≤ T by linarith) hk
  exact ⟨hf.smooth,hf.regular.trans he,hf.error.trans (mul_le_mul_of_nonneg_right he hd)⟩
lemma analytic (hf : AnalyticAt ℂ f z) (hr : jetNorm f z ≤ T^k) : JetCap T δ z k f :=
  ⟨hf.restrictScalars.contDiffAt,hr,by rw [dbar_jet_zero hf]; positivity⟩
lemma zero : JetCap T δ z 0 (fun _ => 0) := analytic hT hd analyticAt_const (by simp [jetNorm])
omit hd in
lemma cost_add : T^k + T^l ≤ T^(max k l+1) := by
  rw [pow_succ]
  have hu : 1 ≤ T := by linarith
  linarith [pow_le_pow_right₀ hu (le_max_left k l),pow_le_pow_right₀ hu (le_max_right k l),
    mul_le_mul_of_nonneg_left hT (pow_nonneg (zero_le_one.trans hu) (max k l))]
lemma add (hf : JetCap T δ z k f) (hg : JetCap T δ z l g) :
    JetCap T δ z (max k l+1) (fun w => f w+g w) := by
  refine ⟨hf.smooth.add hg.smooth,?_,?_⟩
  · exact (jetNorm_add (hf.smooth.differentiableAt (by norm_num)) (hg.smooth.differentiableAt (by norm_num))).trans
      ((add_le_add hf.regular hg.regular).trans (cost_add hT))
  refine (dbar_jet_add hf.smooth hg.smooth).trans ((add_le_add hf.error hg.error).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (cost_add hT) hd
omit hd in
lemma compose (hf : JetCap T δ z k f) (hg : AnalyticAt ℂ g (f z))
    (h₀ : ‖g (f z)‖ ≤ T^l) (h₁ : ‖deriv g (f z)‖ ≤ T^l)
    (h₂ : ‖deriv (deriv g) (f z)‖ ≤ T^l) :
    JetCap T δ z (l+k+1+k) (g ∘ f) := by
  have ht : 1 ≤ T := by linarith
  have hu (G : ℂ → ℂ) (hG : AnalyticAt ℂ G (f z)) (h₀ : ‖G (f z)‖ ≤ T^l)
      (h₁ : ‖deriv G (f z)‖ ≤ T^l) : jetNorm (G ∘ f) z ≤ T^(l+k+1) := by
    rw [jetNorm_comp (hf.smooth.differentiableAt (by norm_num)) hG.differentiableAt]
    have he := mul_le_mul h₁ ((deriv_le_jetNorm _ _).trans hf.regular) (norm_nonneg _) (by positivity)
    rw [← pow_add] at he
    refine (add_le_add h₀ he).trans ?_
    simpa only [max_eq_right (Nat.le_add_right l k)] using cost_add (k := l) (l := l+k) hT
  refine ⟨hg.restrictScalars.contDiffAt.comp z hf.smooth,
    (hu _ hg h₀ h₁).trans (pow_le_pow_right₀ ht (Nat.le_add_right _ _)),?_⟩
  rw [pow_add,mul_assoc]
  exact (dbar_jet_comp hf.smooth hg).trans
    (mul_le_mul (hu _ hg.deriv h₁ h₂) hf.error (jetNorm_nonneg _ _) (by positivity))
omit hd in
lemma scale (hf : JetCap T δ z k f) (c : ℂ) (hc : ‖c‖ ≤ T) :
    JetCap T δ z (1+k+k+1+k) (fun w => c * f w) := by
  let g := fun w : ℂ => c*w
  have he : deriv g = fun _ => c := funext fun w => by simp [g]
  have hg : AnalyticAt ℂ g (f z) := analyticAt_const.mul analyticAt_id
  have hr : ‖g (f z)‖ ≤ T^(1+k) := by
    rw [pow_add,pow_one,show g (f z)=c*f z from rfl,norm_mul]
    exact mul_le_mul hc ((val_le_jetNorm _ _).trans hf.regular) (norm_nonneg _) (by linarith)
  have h₁ : ‖deriv g (f z)‖ ≤ T^(1+k) := by
    rw [he]
    exact hc.trans (le_self_pow₀ (by linarith) (by omega))
  have h₂ : ‖deriv (deriv g) (f z)‖ ≤ T^(1+k) := by rw [he,deriv_const,norm_zero]; positivity
  exact hf.compose hT hg hr h₁ h₂
omit hd in
lemma exp (hf : JetCap T δ z k f) (he : ‖Complex.exp (f z)‖ ≤ T^2) :
    JetCap T δ z (2+k+1+k) (Complex.exp ∘ f) := by
  have hh : deriv Complex.exp = Complex.exp := funext fun z => (Complex.hasDerivAt_exp z).deriv
  exact hf.compose hT analyticAt_cexp he (by rwa [hh]) (by rwa [hh,hh])
end JetCap
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.Flags.Drifting.Cap
section -- module Hilbert16.Flags.Drifting.EnvelopeJet
noncomputable section
open Filter Function Set Topology Complex Metric
namespace Hilbert16.Flags
open CauchyGreen
private lemma correction_disc {z : ℂ} {q : ℝ} (hz : 2 ≤ z.re) (hq : 0 ≤ q) (k : ℕ) :
    ‖iteratedDeriv k (correction q) z‖ ≤ (k.factorial:ℝ)*(Real.exp 1 * ‖Complex.exp z‖) := by
  have hr (w : ℂ) (hw : w ∈ closedBall z 1) : 1 ≤ w.re ∧ w.re ≤ 1+z.re := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have ht := abs_le.mp ((abs_re_le_norm (w-z)).trans hw)
    simp only [sub_re] at ht
    constructor <;> linarith
  have ha : DifferentiableOn ℂ (correction q) (closedBall z 1) :=
    fun w hw => (correction_analytic (by linarith [(hr w hw).1]) q).differentiableAt.differentiableWithinAt
  have hb (w : ℂ) (hw : w ∈ sphere z 1) : ‖correction q w‖ ≤ Real.exp 1 * ‖Complex.exp z‖ := by
    obtain ⟨hl,hu⟩ := hr w (sphere_subset_closedBall hw)
    have he := hl.trans (re_le_norm w)
    rw [norm_correction q (lt_of_lt_of_le zero_lt_one he)]
    refine (div_le_self (norm_nonneg _) (Real.one_le_rpow he hq)).trans ?_
    rw [norm_exp,norm_exp,← Real.exp_add]
    exact Real.exp_le_exp.mpr hu
  simpa only [one_pow,div_one] using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos
    (ha.diffContOnCl_ball Subset.rfl) hb
variable {β ι : Type} {m : Filter β}
public structure JetCover (m : Filter β) where
  T : β → ℝ
  grows : Tendsto T m atTop
  δ : β → ℝ
  nonneg : ∀ x,0 ≤ δ x
  point : β → ℂ
namespace JetCover
variable (C : JetCover m) {f g : β → ℂ → ℂ}
public def Has (f : β → ℂ → ℂ) : Prop := ∃ k,∀ᶠ x in m,JetCap (C.T x) (C.δ x) (C.point x) k (f x)
variable {C}
lemma Has.add (hf : C.Has f) (hg : C.Has g) : C.Has (fun x z => f x z+g x z) := by
  obtain ⟨k,hf⟩ := hf
  obtain ⟨l,hg⟩ := hg
  refine ⟨max k l+1,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop 2,hf,hg] with x ht hf hg
  exact hf.add ht (C.nonneg _) hg
lemma Has.scale (hf : C.Has f) (c : ℂ) : C.Has (fun x z => c*f x z) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨1+k+k+1+k,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop 2,hf,C.grows.eventually_ge_atTop ‖c‖] with x ht hf hg
  exact hf.scale ht c hg
lemma Has.sub (hf : C.Has f) (hg : C.Has g) : C.Has (fun x z => f x z-g x z) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using hf.add (hg.scale (-1))
lemma Has.sum {F : ι → β → ℂ → ℂ} {s : Finset ι} (h : ∀ j ∈ s,C.Has (F j)) :
    C.Has (fun x z => ∑ j ∈ s,F j x z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,(C.grows.eventually_ge_atTop 2).mono fun x hx => JetCap.zero hx (C.nonneg _)⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
lemma Has.exp (hf : C.Has f) (he : ∀ᶠ x in m,‖Complex.exp (f x (C.point x))‖ ≤ C.T x^2) :
    C.Has (fun x z => Complex.exp (f x z)) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨2+k+1+k,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop 2,hf,he] with x ht hf hg
  exact hf.exp ht hg
lemma Has.correct {q : ℝ} (hf : C.Has f) (hq : 0 ≤ q)
    (he : ∀ᶠ x in m,‖Complex.exp (f x (C.point x))‖ ≤ C.T x^2)
    (hh : ∀ᶠ x in m,2 ≤ (f x (C.point x)).re) :
    C.Has (fun x z => correction q (f x z)) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨3+k+1+k,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop (2*Real.exp 1),C.grows.eventually_ge_atTop 2,hf,he,hh] with x hm ht hf he hh
  let z := f x (C.point x)
  have hp (n : ℕ) (hn : (n.factorial:ℝ) ≤ 2) : ‖iteratedDeriv n (correction q) z‖ ≤ C.T x^3 := calc
    _ ≤ _ := correction_disc hh hq n
    _ ≤ 2*(Real.exp 1*C.T x^2) := by gcongr
    _ = (2*Real.exp 1)*C.T x^2 := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (C.T x))]
  refine hf.compose (g := correction q) (f := f x) ht (correction_analytic (by linarith) q) ?_ ?_ ?_
  · simpa only [iteratedDeriv_zero] using hp 0 (by norm_num)
  · simpa only [iteratedDeriv_one] using hp 1 (by norm_num)
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hp 2 (by norm_num)
end JetCover
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Drifting.EnvelopeJet
section -- module Hilbert16.Flags.Drifting.Background
noncomputable section
open Filter Asymptotics Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (B W Y : ℝ) {i : Fin (n+1)}
public def driftWindow : Set ℂ := {z | -B-1 < z.re ∧ |z.im| * L.rate a b 0 z.re ≤ W}
public structure Drifting : Prop where
  positive : 0 < W
  seam : ∀ u : ℝ, -B-1 < u → ∀ j, L.dep j → AnalyticAt ℂ (b j) u
  symmetric : ∀ z ∈ L.driftWindow a b B W, ∀ j, L.dep j → b j (conj z) = conj (b j z)
  smooth : ∀ z ∈ L.driftWindow a b B W, ∀ j, L.dep j → ContDiffAt ℝ 2 (b j) z
  size : ∀ z ∈ L.driftWindow a b B W, ∀ j, L.dep j → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (b j) z‖ ≤ Y
namespace Drifting
variable {L a b B W Y} {z : ℂ} {u : ℝ} (h : L.Drifting a b B W Y)
include h
lemma restrict {B' : ℝ} (hB : B' ≤ B) : L.Drifting a b B' W Y := by
  have hs : L.driftWindow a b B' W ⊆ L.driftWindow a b B W := fun _ hz => ⟨by linarith [hz.1],hz.2⟩
  exact ⟨h.positive,fun u hu => h.seam u (by linarith),
    fun _ hz => h.symmetric _ (hs hz),fun _ hz => h.smooth _ (hs hz),fun _ hz => h.size _ (hs hz)⟩
lemma mem (hu : -B-1 < u) : (u:ℂ) ∈ L.driftWindow a b B W :=
  ⟨hu,by simpa using h.positive.le⟩
lemma real (hu : -B-1 < u) (i) (hi : L.dep i) : (b i u).im = 0 := by
  have he := congrArg Complex.im (h.symmetric _ (h.mem hu) i hi)
  rw [conj_ofReal,conj_im] at he
  linarith
lemma bounded (z : ℂ) (hz : z ∈ L.driftWindow a b B W) (i) (hi : L.dep i) : ‖b i z‖ ≤ Y := by
  simpa only [norm_iteratedFDeriv_zero] using h.size z hz i hi 0 (by norm_num)
lemma derivative (hz : z ∈ L.driftWindow a b B W) (hi : L.dep i) (w : ℂ) (hw : ‖w‖=1) :
    ‖fderiv ℝ (b i) z w‖ ≤ Y := by
  have he := (fderiv ℝ (b i) z).le_opNorm w
  rw [hw,mul_one] at he
  exact he.trans (by simpa only [norm_iteratedFDeriv_one] using h.size z hz i hi 1 (by norm_num))
lemma line (hu : -B-1 < u) (hi : L.dep i) :
    HasDerivAt (fun v : ℝ => (b i v).re) (fderiv ℝ (b i) u 1).re u := by
  have he := (h.smooth _ (h.mem hu) i hi).differentiableAt (by norm_num)
  have hs := he.hasFDerivAt.comp_hasDerivAt u (ofRealCLM.hasFDerivAt (x := u)).hasDerivAt
  exact reCLM.hasFDerivAt.comp_hasDerivAt _ hs
end Drifting
public abbrev DriftPacket := Σ a : α, {b // L.Drifting a b B W Y} × Ici (-B)
public abbrev driftPackets : Filter (L.DriftPacket B W Y) := comap Sigma.fst l
variable {B W Y}
theorem driftPackets_iff {P : L.DriftPacket B W Y → Prop} :
    (∀ᶠ p in L.driftPackets B W Y, P p) ↔
      ∀ᶠ a in l, ∀ b (h : L.Drifting a b B W Y) u (hu : -B ≤ u), P ⟨a,⟨b,h⟩,⟨u,hu⟩⟩ := by
  rw [driftPackets, eventually_comap]
  constructor
  · exact fun h => h.mono fun a ha b hb u hu => ha ⟨a,⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  intro h
  filter_upwards [h] with a ha
  rintro ⟨a',⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  exact ha b hb u hu
lemma drift_lower (p : L.DriftPacket B W Y) : -B-1 < p.2.2.val := (sub_lt_self _ one_pos).trans_le p.2.2.2
public def driftRay (B W Y : ℝ) : L.Ray (L.driftPackets B W Y) where
  anchor p := p.1
  far := .inl tendsto_comap
  height p := p.2.2.1
  backstep := B
  lower := Eventually.of_forall fun p => p.2.2.2
  test p := p.2.1.1
  real p := p.2.1.2.real (L.drift_lower p)
  bounded i hi := by
    refine IsBigO.of_bound Y (Eventually.of_forall fun p => ?_)
    rw [norm_one, mul_one]
    exact (abs_re_le_norm _).trans (p.2.1.2.bounded _ (p.2.1.2.mem (L.drift_lower p)) i hi)
theorem drift_smooth (B W Y : ℝ) : (L.driftRay B W Y).Smooth := by
  let R := L.driftRay B W Y
  have hd : ∀ p : L.DriftPacket B W Y, ∀ i, L.dep i →
      HasDerivAt (R.bgFn i p) (fderiv ℝ (R.test p i) (R.height p) 1).re (R.height p) :=
    fun p i hi => p.2.1.2.line (L.drift_lower p) hi
  refine ⟨Eventually.of_forall fun p => ?_,
    Eventually.of_forall fun p i hi => (hd _ _ hi).differentiableAt, fun i hi => ?_⟩
  · exact (eventually_gt_nhds (L.drift_lower p)).mono fun u hu => p.2.1.2.real hu
  refine IsBigO.of_bound Y (Eventually.of_forall fun p => ?_)
  rw [Ray.bgD, (hd p i hi).deriv, norm_one, mul_one]
  exact (abs_re_le_norm _).trans (p.2.1.2.derivative (p.2.1.2.mem (L.drift_lower p)) hi _ norm_one)
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Background
section -- module Hilbert16.Flags.Drifting.Smooth
noncomputable section
open Filter Set Complex Topology
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n m : ℕ} (L : Layout f l n)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {B W Y : ℝ} {i : Fin (n+1)}
theorem path_smooth {s : ℂ} {p : Fin (n+1)} (hb : ∀ j ≤ p, L.dep j → ContDiffAt ℝ m (b j) s)
    (hc : ∀ j ≤ p, L.capped j → L.denominator a b j s ≠ 0) :
    ∀ i ≤ p, ContDiffAt ℝ m (L.path a b i) s := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hip
    have hprev : ∀ j < i, ContDiffAt ℝ m (L.path a b j) s := fun j h => ih j h (h.le.trans hip)
    have hs : ContDiffAt ℝ m (fun t => (L.slow i a : ℂ) * Complex.exp t) s :=
      contDiffAt_const.mul contDiffAt_id.cexp
    rw [show L.path a b i = fun t => L.rule a i (b i t) t (fun j => L.path a b j t)
      from funext (L.path_rule a b i)]
    unfold rule
    split_ifs with hd h0 hp hcap
    · refine (ContDiffAt.sum fun j _ => ?_).add (hb i hip hd)
      by_cases hz : L.coeff i j = 0
      · simp [hz, contDiffAt_const]
      · exact contDiffAt_const.mul (hprev j ((L.coeff_le_child hz).trans_lt (L.child_lt hd))).cexp
    · exact hs
    · have hk := hprev _ ((L.root_le _).trans_lt (prev_lt h0))
      exact (((analyticAt_iterate_cexp _ _).restrictScalars.contDiffAt.comp _ (hk.cexp.pow 2)).pow 2).add hs
    · have hy : ContDiffAt ℝ m (fun t => (L.eta i a : ℂ) * Complex.exp (L.path a b (L.cap i) t)) s :=
        contDiffAt_const.mul (hprev _ (L.cap_spec hcap).1).cexp
      have hv : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (L.denominator a b i s) :=
        analyticAt_id.inv (hc i hip hcap)
      simp only [div_eq_mul_inv]
      exact (hprev _ (prev_lt h0)).add ((hs.mul hy).mul
        (hv.restrictScalars.contDiffAt.comp s (hs.add hy)))
    · exact (hprev _ (prev_lt h0)).add hs
theorem sideFn_smooth {s : ℂ}
    (ha : ∀ j ≤ i, ContDiffAt ℝ m (L.path a b j) s)
    (hp : 0 < (L.path a b i s).re) (A K : ℝ) :
    ContDiffAt ℝ m (L.sideFn a b i A K) s := by
  have hi := ha i le_rfl
  exact (hi.cexp.sub (contDiffAt_const.mul (ContDiffAt.sum
    (fun j hj => (ha j (Finset.mem_Iio.mp hj).le).cexp)))).sub
    ((correction_analytic hp K).restrictScalars.contDiffAt.comp s hi)
variable {L}
lemma Drifting.path_seam (h : L.Drifting a b B W Y) (ha : L.Ready a) {u : ℝ} (hu : -B-1 < u) (i) :
    AnalyticAt ℂ (L.path a b i) u := L.path_analytic_real ha u (h.real hu) (h.seam u hu) i
lemma Drifting.rate_seam (h : L.Drifting a b B W Y) (ha : L.Ready a) {u : ℝ} (hu : -B-1 < u) (i) :
    AnalyticAt ℝ (L.rate a b i) u := (analytic_re_real (h.path_seam ha hu i)).deriv
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Smooth
section -- module Hilbert16.Flags.Drifting.Formula
noncomputable section
open Filter Function Set Complex Topology
open scoped Classical
namespace Hilbert16.CauchyGreen
lemma dbar_fun_sum {α : Type} {s : Finset α} {f : α → ℂ → ℂ} {z : ℂ}
    (hf : ∀ j ∈ s,DifferentiableAt ℝ (f j) z) :
    dbar (fun w => ∑ j ∈ s, f j w) z = ∑ j ∈ s, dbar (f j) z := by
  simp only [dbar,fderiv_fun_sum hf,sum_apply,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
lemma weighted_dbar {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    dbar (fun w => c*exp (f w)) z = c*exp (f z)*dbar f z := by
  rw [dbar_mul (differentiableAt_const c) hf.cexp,dbar_eq_zero (differentiableAt_const c),Gluing.dbar_exp hf]
  ring
end Hilbert16.CauchyGreen
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j k : Fin (n+1)} {z : ℂ}
lemma free_analytic (hc : ∀ j ≤ i, L.capped j → L.denominator a b j z ≠ 0) (hi : ¬ L.dep i) :
    AnalyticAt ℂ (L.path a b i) z := by
  let b' : Fin (n+1) → ℂ → ℂ := fun _ _ => 0
  rw [show L.path a b i = L.path a b' i from funext fun w => L.free_path_independent _ _ _ _ hi]
  refine L.path_analytic (fun j _ _ => analyticAt_const) ?_ i le_rfl
  intro j hj hk
  rw [denominator,L.free_path_independent a b' b z (L.cap_spec hk).2.2.2]
  exact hc j hj hk
public def sources (i : Fin (n+1)) := Finset.univ.filter fun j => L.coeff i j ≠ 0
lemma source_lt (hi : L.dep i) (hj : j ∈ L.sources i) : j < i :=
  (L.coeff_le_child (Finset.mem_filter.mp hj).2).trans_lt (L.child_lt hi)
lemma path_sum (hi : L.dep i) :
    L.path a b i = fun w => (∑ j ∈ L.sources i, (L.coeff i j:ℂ)*exp (L.path a b j w)) + b i w := by
  funext w
  rw [L.path_rule,rule,if_pos hi]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have h : L.coeff i j = 0 := by simpa [sources] using hj
  simp [h]
lemma path_dbar_sum (hi : L.dep i) (hb : DifferentiableAt ℝ (b i) z)
    (hp : ∀ j < i, DifferentiableAt ℝ (L.path a b j) z) :
    dbar (L.path a b i) z =
      (∑ j ∈ L.sources i, (L.coeff i j:ℂ)*exp (L.path a b j z)*dbar (L.path a b j) z) + dbar (b i) z := by
  have hf j (hj : j ∈ L.sources i) : DifferentiableAt ℝ
      (fun w => (L.coeff i j:ℂ)*exp (L.path a b j w)) z :=
    (hp j (L.source_lt hi hj)).cexp.const_mul _
  rw [L.path_sum hi,Gluing.dbar_add (DifferentiableAt.fun_sum hf) hb,dbar_fun_sum hf]
  congr 1
  exact Finset.sum_congr rfl fun j hj => weighted_dbar (hp j (L.source_lt hi hj)) _
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Formula
section -- module Hilbert16.Flags.Drifting.Line
noncomputable section
open Filter Asymptotics Function Set Complex Topology
namespace Hilbert16.Flags
theorem norm_deriv_along_line {f : ℂ → ℂ} {s : ℝ → ℂ} {e : ℂ} {v : ℝ}
    (hs : ∀ t, HasDerivAt s e t) (k : ℕ) (hf : ContDiffAt ℝ k f (s v)) :
    ‖iteratedDeriv k (f ∘ s) v‖ ≤ ‖e‖^k * ‖iteratedFDeriv ℝ k f (s v)‖ := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hz : ContDiffAt ℝ (k+1) f (s v) := by simpa only [Nat.cast_succ] using hf
    let g := fun z => fderiv ℝ f z e
    have hg : ContDiffAt ℝ k g (s v) := (hz.fderiv_right le_rfl).clm_apply contDiffAt_const
    have hv : deriv (f ∘ s) =ᶠ[𝓝 v] g ∘ s := by
      have hu : ContDiffAt ℝ 1 f (s v) := hz.of_le (by simp)
      filter_upwards [(hs v).continuousAt.eventually (hu.eventually (by simp))] with t ht
      exact ((ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hs t)).deriv
    have hu := norm_iteratedFDeriv_clm_apply_const (c := e) (n := k) (hz.fderiv_right le_rfl) le_rfl
    rw [norm_iteratedFDeriv_fderiv] at hu
    rw [iteratedDeriv_succ',hv.iteratedDeriv_eq,pow_succ,mul_assoc]
    exact (ih hg).trans (mul_le_mul_of_nonneg_left hu (by positivity))
namespace Layout.Ray.Slice
variable {α β γ : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i : Fin (n+1)}
  {Y : ℝ} (S : R.Slice w q)
theorem real_test
    (hh : ∀ᶠ a in q, ContDiffAt ℝ m (R.test (S.idx a) i) (S.atPt a) ∧
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k (R.test (S.idx a) i) (S.atPt a)‖ ≤ Y) :
    Jet m q S.time (S.test i) 1 1 := by
  simp only [← S.line_time] at hh
  refine ⟨hh.mono fun a h => h.1.comp _ (S.line_analytic a _).contDiffAt,fun k hk => ?_⟩
  refine IsBigO.of_bound (‖S.direction‖^k * Y) ?_
  filter_upwards [hh] with a h
  change ‖iteratedDeriv k (R.test (S.idx a) i ∘ S.line a) (S.time a)‖ ≤ _
  simp only [cost, Pi.one_apply,one_pow,mul_one,norm_one]
  exact (norm_deriv_along_line (S.line_deriv a) k (h.1.of_le (by exact_mod_cast hk))).trans
    (mul_le_mul_of_nonneg_left (h.2 k hk) (by positivity))
end Layout.Ray.Slice
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Drifting.Line
section -- module Hilbert16.Flags.Drifting.Jets
noncomputable section
open Filter Asymptotics Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α γ : Type} {l : Filter α} {q : Filter γ} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {B W Y C : ℝ} {i j r : Fin (n+1)} {w : L.DriftPacket B W Y → ℝ}
public def DriftCover (w : L.DriftPacket B W Y → ℝ) : Prop :=
  ∀ᶠ p in slab (L.driftPackets B W Y) w, point p.1.2.2.val p.2 ∈ L.driftWindow p.1.1 p.1.2.1.val B W
theorem drift_cover [l.NeBot] (hC : C ≤ W) (i : Fin (n+1)) :
    L.DriftCover ((L.driftRay B W Y).strip i C) := by
  let R := L.driftRay B W Y
  have hs := L.drift_smooth B W Y
  filter_upwards [slab_width,slab_fst.eventually (hs.rate_order (Fin.zero_le i)),
    slab_fst.eventually ((hs.D_grows i).eventually_gt_atTop 0)] with p hp ho hd
  simp only [driftWindow,mem_ofPred_eq,point_re,point_im]
  exact ⟨L.drift_lower _,(mul_le_mul_of_nonneg_left ho (abs_nonneg _)).trans (((le_div_iff₀ hd).mp hp).trans hC)⟩
lemma drift_cover_zero : L.DriftCover (B := B) (W := W) (Y := Y) 0 := by
  filter_upwards [slab_width] with p hp
  rw [abs_nonpos_iff.mp hp,point_zero]
  exact p.1.2.1.2.mem (L.drift_lower _)
variable {L}
lemma DriftCover.test (h : L.DriftCover w) (S : (L.driftRay B W Y).Slice w q) (hj : L.dep j) :
    Jet 2 q S.time (S.test j) 1 1 := by
  refine S.real_test (Y := Y) ?_
  filter_upwards [S.far.eventually h] with p hp
  exact ⟨(S.idx p).2.1.2.smooth _ hp j hj,(S.idx p).2.1.2.size _ hp j hj⟩
lemma DriftCover.controlled (h : L.DriftCover w) (i : Fin (n+1)) :
    (L.driftRay B W Y).Controlled w i := by
  let R := L.driftRay B W Y
  have hh : ∀ᶠ p in slab (L.driftPackets B W Y) w, ∀ j, L.dep j →
      DifferentiableAt ℝ (R.B j p.1) p.2 ∧ ‖slope (R.B j) p‖ ≤ Y := by
    filter_upwards [h] with p hp j hj
    have hf := (p.1.2.1.2.smooth _ hp j hj).differentiableAt (by norm_num)
    have hd := hf.hasFDerivAt.comp_hasDerivAt _ (point_deriv _ _)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show slope (R.B j) p = _ from hd.deriv]
    exact p.1.2.1.2.derivative hp hj _ norm_I
  refine ⟨fun j _ hj => hh.mono fun _ hp => (hp j hj).1, fun j _ hj => IsBigO.of_bound Y ?_⟩
  filter_upwards [hh] with p hp
  rw [norm_one,mul_one]
  exact (hp j hj).2
variable [l.NeBot]
lemma DriftCover.bounds (h : L.DriftCover w) (S : (L.driftRay B W Y).Slice w q)
    (hw : Width (L.driftPackets B W Y) w ((L.driftRay B W Y).D i)) :
    S.Bounds 2 i :=
  S.bounds (L.drift_smooth B W Y) i hw (h.controlled i) (fun _ _ hj => h.test S hj)
lemma DriftCover.taylor (h : L.DriftCover w) (hr : L.dep r)
    (hw : Width (L.driftPackets B W Y) w ((L.driftRay B W Y).D (L.child r))) :
    ∀ᶠ p in slab (L.driftPackets B W Y) w, |(sample ((L.driftRay B W Y).P r) p).re - (L.driftRay B W Y).F r p.1|
      ≤ (L.driftRay B W Y).F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  let R := L.driftRay B W Y
  refine (L.drift_smooth B W Y).child_taylor hr hw (h.controlled _) (fun _ hi => h.test (R.vertical w) hi) ?_
  refine Eventually.of_forall fun a => ?_
  have hc : Continuous (fun v : ℝ => |v| * R.D 0 a) := continuous_abs.mul continuous_const
  have hh : |(0:ℝ)| * R.D 0 a < W := by simpa using a.2.1.2.positive
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with v hv
  have hu : point (R.height a) v ∈ L.driftWindow a.1 a.2.1.val B W := by
    simp only [driftWindow,mem_ofPred_eq,point_re,point_im]
    exact ⟨L.drift_lower a,hv.le⟩
  have he := L.path_conj (R.anchor a) (a.2.1.2.symmetric _ hu) r
  change (L.path (R.anchor a) (R.test a) r (point (R.height a) (-v))).re = _
  rw [point_neg]
  exact (congrArg Complex.re he).trans (conj_re _)
variable (L) (B W Y : ℝ)
theorem drift_rates :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ u, -B ≤ u → ∀ i,
      PointRate (L.realPath a b i) u ∧ ∀ j < i, PointRate (L.realPath a b i - L.realPath a b j) u := by
  let R := L.driftRay B W Y
  have h := L.drift_smooth B W Y
  have hb (i : Fin (n+1)) : R.horizontal.Bounds 2 i :=
    L.drift_cover_zero.bounds R.horizontal (zero_width _ _)
  have hp : ∀ᶠ p in L.driftPackets B W Y, ∀ i, PointRate (R.realFn i p) (R.height p) ∧
      ∀ j < i, PointRate (R.realFn i p - R.realFn j p) (R.height p) := by
    refine eventually_all.mpr fun i => ((hb i).real_value h).and (eventually_all.mpr fun j => ?_)
    by_cases hj : j < i
    · exact ((hb i).real_gap h hj (hb j)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ he => (hj he).elim
  exact L.driftPackets_iff.mp hp
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Jets
section -- module Hilbert16.Flags.Drifting.Chain
noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ}
namespace Ray
variable (R : L.Ray m)
public def site (p : β × ℝ) := point (R.height p.1) p.2
public def logPath (j : Fin (n+1)) (p : β × ℝ) := L.path (R.anchor p.1) (R.test p.1) j
public def defect (j : Fin (n+1)) (p : β × ℝ) := dbar (R.logPath j p) (R.site p)
public structure SmoothSlab (w : β → ℝ) (i : Fin (n+1)) : Prop where
  smooth : R.Smooth
  width : Width m w (R.D i)
  controlled : R.Controlled w i
  test : ∀ᶠ p in slab m w, ∀ j ≤ i,L.dep j → ContDiffAt ℝ 2 (R.test p.1 j) (R.site p)
variable {R} [l.NeBot]
private lemma Smooth.chain (h : R.Smooth)
    (hi : L.dep i) (hj : L.coeff i j ≠ 0) : R.W j =O[m] R.D i := by
  have hv := (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows
    (h.dep_remainder hi (fun j _ => h.rates j))).2
  rcases (L.coeff_le_child hj).eq_or_lt with rfl|hj
  · exact hv
  exact ((h.rates _).W_small (h.rates _) hj).isBigO.trans hv
namespace SmoothSlab
variable (h : R.SmoothSlab w i)
include h
lemma mono (hj : j ≤ i) : R.SmoothSlab w j :=
  ⟨h.smooth,h.width.mono (h.smooth.D_bigO hj),h.controlled.mono hj,
    h.test.mono fun _ ht k hk => ht k (hk.trans hj)⟩
lemma regular : ∀ᶠ p in slab m w, ∀ j ≤ i, ContDiffAt ℝ 2 (R.logPath j p) (R.site p) := by
  filter_upwards [h.test,h.smooth.no_poles h.width h.controlled] with p ht hc
  exact L.path_smooth ht hc
lemma free (hi : ¬ L.dep i) : ∀ᶠ p in slab m w, AnalyticAt ℂ (R.logPath i p) (R.site p) :=
  (h.smooth.no_poles h.width h.controlled).mono fun _ hc => L.free_analytic hc hi
lemma amplitude : (fun p => exp (R.logPath i p (R.site p))) =O[slab m w] (R.Z i ∘ Prod.fst) :=
  (h.smooth.angular _ h.width h.controlled).value.exp_order h.width
lemma one_rate : (fun _ => (1:ℝ)) =O[slab m w] (R.D i ∘ Prod.fst) :=
  ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto ((h.smooth.D_grows i).comp slab_fst)).isBigO
lemma propagate {δ : β × ℝ → ℝ}
    (hb : ∀ j ≤ i, L.dep j → (fun p => dbar (R.test p.1 j) (R.site p)) =O[slab m w] δ)
    (hj : j ≤ i) : R.defect j =O[slab m w] ((R.D j ∘ Prod.fst)*δ) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : L.dep j
    · have hu (k) (hk : k ∈ L.sources j) :
          (fun p => (L.coeff j k:ℂ)*exp (R.logPath k p (R.site p))*R.defect k p)
            =O[slab m w] ((R.D j ∘ Prod.fst)*δ) := by
        have hl := L.source_lt hd hk
        have he := hl.le.trans hj
        have hv := ((h.mono he).amplitude.const_mul_left (L.coeff j k:ℂ)).mul (ih k hl he)
        have ht := (h.smooth.chain hd (Finset.mem_filter.mp hk).2).comp_tendsto (slab_fst (w := w))
        refine hv.trans ?_
        exact (ht.mul (isBigO_refl δ _)).congr_left fun _ => mul_assoc _ _ _
      have hv : δ =O[slab m w] ((R.D j ∘ Prod.fst)*δ) :=
        ((h.mono hj).one_rate.mul (isBigO_refl δ _)).congr_left fun _ => one_mul _
      refine ((IsBigO.sum hu).add ((hb j hj hd).trans hv)).congr' ?_ .rfl
      filter_upwards [h.regular,h.test] with p hp ht
      rw [Finset.sum_apply]
      exact (L.path_dbar_sum hd ((ht j hj hd).differentiableAt (by norm_num))
        (fun k hk => (hp k (hk.le.trans hj)).differentiableAt (by norm_num))).symm
    refine (isBigO_zero _ _).congr' ?_ .rfl
    exact ((h.mono hj).free hd).mono fun _ hp => (dbar_eq_zero hp.differentiableAt).symm
end SmoothSlab
end Ray
variable {B W Y C : ℝ}
theorem driftSmoothSlab [l.NeBot] (L : Layout f l n) (hC : C ≤ W) (i : Fin (n+1)) :
    let R := L.driftRay B W Y
    R.SmoothSlab (R.strip i C) i := by
  have hs := L.drift_smooth B W Y
  have hc := L.drift_cover (B := B) (Y := Y) hC i
  exact ⟨hs,hs.width C i,hc.controlled i,hc.mono fun p hp j _ hj => p.1.2.1.2.smooth _ hp j hj⟩
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Chain
section -- module Hilbert16.Flags.Drifting.Wide
noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ}
public def biggest (L : Layout f l n) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :=
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  v (Finite.exists_max v).choose
theorem biggest_cases (L : Layout f l n) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    L.biggest i u = 0 ∨ ∃ j ≤ i, L.dep j ∧ L.biggest i u = u j := by
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  let j := (Finite.exists_max v).choose
  change v j = 0 ∨ _
  by_cases h : j ≤ i ∧ L.dep j
  · exact .inr ⟨j,h.1,h.2,if_pos h⟩
  exact .inl (if_neg h)
theorem le_biggest (L : Layout f l n) (u : Fin (n+1) → ℝ) (hj : j ≤ i) (hd : L.dep j) :
    u j ≤ L.biggest i u := by
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  exact (show v j = u j from if_pos ⟨hj,hd⟩).symm.le.trans ((Finite.exists_max v).choose_spec j)
lemma biggest_nonneg (L : Layout f l n) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    0 ≤ L.biggest i u := by
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  exact (show v 0 = 0 from if_neg fun h => L.zero_free h.2).symm.le.trans ((Finite.exists_max v).choose_spec 0)
public def baseError (L : Layout f l n) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  L.biggest i fun j => ‖dbar (b j) z‖
namespace Ray
variable [l.NeBot] {R : L.Ray m}
lemma log_order (hj : j ≤ i) : R.F j ≤ᶠ[m] R.F i := by
  rcases hj.eq_or_lt with rfl|hj
  · exact .of_forall fun _ => le_rfl
  exact (((R.grows i).2.1 j hj).eventually_ge_atTop 0).mono fun _ he => sub_nonneg.mp he
lemma slow_floor (R : L.Ray m) (i : Fin (n+1)) :
    ∀ᶠ a in m,Real.exp (R.height a) ≤ R.F i a := by
  filter_upwards [log_order (R := R) (Fin.zero_le i),R.far.anchors.mono fun _ h => h.2]
    with a ha hh
  refine le_trans ?_ ha
  rw [R.eq_zero,X,slow,if_pos rfl]
  exact le_mul_of_one_le_left (Real.exp_pos _).le hh
namespace SmoothSlab
variable (h : R.SmoothSlab w i)
include h
lemma defect_bound : ∃ C > 0, ∀ᶠ p in slab m w,
    ‖R.defect i p‖ ≤ C*R.D i p.1 * L.baseError (R.test p.1) i (R.site p) := by
  let δ := fun p : β × ℝ => L.baseError (R.test p.1) i (R.site p)
  have hb (j) (hj : j ≤ i) (hd : L.dep j) :
      (fun p => dbar (R.test p.1 j) (R.site p)) =O[slab m w] δ := by
    refine IsBigO.of_bound' (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ δ p from L.biggest_nonneg _ _)]
    exact L.le_biggest (fun k => ‖dbar (R.test p.1 k) (R.site p)‖) hj hd
  obtain ⟨C,hb⟩ := (h.propagate hb le_rfl).bound
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  filter_upwards [hb,slab_fst.eventually ((h.smooth.D_grows i).eventually_ge_atTop 0)] with p he hp
  rw [Pi.mul_apply,comp_apply,Real.norm_of_nonneg (mul_nonneg hp (show 0 ≤ δ p from L.biggest_nonneg _ _)),← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hp) (L.biggest_nonneg _ _))
lemma vertical_bound : ∀ᶠ p in slab m w,
    ‖fderiv ℝ (R.logPath i p) (R.site p) I‖ ≤ 3/2 * R.D i p.1 := by
  have he := (h.smooth.angular _ h.width h.controlled).value
  filter_upwards [he.normalized.norm.eventually_le_const (show ‖I‖ < 3/2 by norm_num),
    slab_fst.eventually he.pos,h.regular] with p he hp hh
  rw [norm_div,base,norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp] at he
  have hd := ((hh i le_rfl).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    p.2 (point_deriv (R.height p.1) p.2)
  exact hd.deriv ▸ he
end SmoothSlab
end Ray
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Wide
section -- module Hilbert16.Flags.Drifting.PathCap
noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ}
public def baseJet (L : Layout f l n) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  L.biggest i fun j => jetNorm (dbar (b j)) z
namespace Ray
variable [l.NeBot] (R : L.Ray m)
public def jetCover (w : β → ℝ) (i : Fin (n+1)) : JetCover (slab m w) where
  T := R.Z i ∘ Prod.fst
  grows := (R.Z_grows i).comp slab_fst
  δ := fun p => L.baseJet (R.test p.1) i (R.site p)
  nonneg _ := L.biggest_nonneg _ _
  point := R.site
lemma rate_exp (h : R.Smooth) (i : Fin (n+1)) : R.D i ≤ᶠ[m] R.Z i := by
  have ht := ((h.rates i).logRate.upper.trans (sq_exp_littleO (R.grows i).1)).bound one_pos
  filter_upwards [ht] with p hp
  change ‖R.D i p‖ ≤ 1*‖R.Z i p‖ at hp
  rw [one_mul,Real.norm_of_nonneg (R.Z_pos _ _).le] at hp
  exact le_of_abs_le hp
namespace SmoothSlab
variable {R} (h : R.SmoothSlab w i)
include h
lemma exp_cap (hj : j ≤ i) : ∀ᶠ p in slab m w,‖exp (R.logPath j p (R.site p))‖ ≤ R.Z i p.1 ^ 2 := by
  have hh := h.mono hj
  filter_upwards [hh.smooth.amplitude hh.width hh.controlled,slab_fst.eventually (R.log_order hj),
    slab_fst.eventually ((R.Z_grows i).eventually_ge_atTop 2)] with p he hj hi
  have hv : R.Z j p.1 ≤ R.Z i p.1 := Real.exp_le_exp.mpr hj
  exact he.2.trans (by nlinarith)
lemma free_cap (hj : j ≤ i) (hd : ¬ L.dep j) : (R.jetCover w i).Has (R.logPath j) := by
  have hh := h.mono hj
  have hm := (hh.smooth.angular _ hh.width hh.controlled).value.norm_bounds (R.grows j).1 hh.width 2
  refine ⟨2,?_⟩
  filter_upwards [hh.free hd,hm,hh.vertical_bound,slab_fst.eventually (R.log_order hj),
    slab_fst.eventually (R.rate_exp h.smooth j),slab_fst.eventually ((R.Z_grows i).eventually_ge_atTop 4)]
      with p ha hm hv he hr ht
  have hg : R.Z j p.1 ≤ R.Z i p.1 := Real.exp_le_exp.mpr he
  have hu : R.F j p.1 + 1 ≤ R.Z j p.1 := Real.add_one_le_exp _
  refine JetCap.analytic (show 2 ≤ R.Z i p.1 by linarith) (L.biggest_nonneg _ _) ha ?_
  have hb := opNorm_vertical (R.logPath j p) (R.site p)
  rw [dbar_eq_zero ha.differentiableAt,norm_zero,mul_zero,add_zero] at hb
  have hh : ‖R.logPath j p (R.site p)‖ ≤ 2*R.F j p.1 := hm.2.2
  change ‖R.logPath j p (R.site p)‖+‖fderiv ℝ (R.logPath j p) (R.site p)‖ ≤ R.Z i p.1^2
  nlinarith
lemma path_cap (hb : ∀ k ≤ i,L.dep k → (R.jetCover w i).Has (fun p => R.test p.1 k))
    (hj : j ≤ i) : (R.jetCover w i).Has (R.logPath j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : L.dep j
    · have he (k) (hk : k ∈ L.sources j) : (R.jetCover w i).Has
          (fun p z => (L.coeff j k:ℂ)*exp (R.logPath k p z)) := by
        have hu := L.source_lt hd hk
        have ht := hu.le.trans hj
        exact ((ih k hu ht).exp (h.exp_cap ht)).scale _
      rw [show R.logPath j = fun p z => (∑ k ∈ L.sources j, (L.coeff j k:ℂ)*exp (R.logPath k p z)) +
        R.test p.1 j z from funext fun _ => L.path_sum hd]
      exact (JetCover.Has.sum he).add (hb j hj hd)
    exact h.free_cap hj hd
lemma side_cap (hb : ∀ k ≤ i,L.dep k → (R.jetCover w i).Has (fun p => R.test p.1 k))
    (A : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (R.jetCover w i).Has (fun p => L.sideFn (R.anchor p.1) (R.test p.1) i A q) := by
  have hm := (h.smooth.angular _ h.width h.controlled).value.norm_bounds (R.grows i).1 h.width 2
  have he (j) (hj : j ≤ i) := (h.path_cap hb hj).exp (h.exp_cap hj)
  have ht := JetCover.Has.sum (s := Finset.Iio i) fun j hj => he j (Finset.mem_Iio.mp hj).le
  have hc := (h.path_cap hb le_rfl).correct hq (h.exp_cap le_rfl) (hm.mono fun _ hh => hh.1)
  exact ((he i le_rfl).sub (ht.scale (A:ℂ))).sub hc
end SmoothSlab
end Ray
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.PathCap
section -- module Hilbert16.Flags.Drifting.Profile
noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags
open CauchyGreen
theorem JetCover.Has.common {β ι : Type} [Finite ι] {m : Filter β} {C : JetCover m}
    {F : ι → β → ℂ → ℂ} (h : ∀ i,C.Has (F i)) :
    ∃ k,∀ᶠ x in m,∀ i,JetCap (C.T x) (C.δ x) (C.point x) k (F i x) := by
  choose n hn using h
  obtain ⟨k,hk⟩ := (finite_range n).bddAbove
  refine ⟨k,?_⟩
  filter_upwards [eventually_all.mpr hn,C.grows.eventually_ge_atTop 2] with x hx ht i
  exact (hx i).mono ht (C.nonneg _) (hk (mem_range_self i))
namespace Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (A p q : ℝ)
public def objectAt (o : {j // j ≤ i} ⊕ Option Bool) : ℂ → ℂ :=
  match o with
  | .inl j => L.path a b j
  | .inr none => Complex.exp ∘ L.path a b i
  | .inr (some true) => L.sideFn a b i A p
  | .inr (some false) => L.sideFn a b i A q
public def JetProfile (k : ℕ) (z : ℂ) : Prop :=
  ∀ o,JetCap (Real.exp (L.realPath a b i z.re)) (L.baseJet b i z) z k (L.objectAt a b i A p q o)
variable {A p q} (B W Y : ℝ)
theorem drift_profile [l.NeBot] (hW : 2 ≤ W) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ k, ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ z ∈ L.angularStrip a b i B 2,
      L.JetProfile a b i A p q k z := by
  let R := L.driftRay B W Y
  let w := R.strip i 2
  have hc : L.DriftCover w := L.drift_cover hW i
  have h : R.SmoothSlab w i := L.driftSmoothSlab hW i
  let C := R.jetCover w i
  have hb (k) (hk : k ≤ i) (hd : L.dep k) : C.Has (fun p => R.test p.1 k) := by
    refine ⟨1,?_⟩
    filter_upwards [hc,C.grows.eventually_ge_atTop (max 1 (2*Y))] with x hx ht
    obtain ⟨ht,hy⟩ := max_le_iff.mp ht
    let b := R.test x.1
    let z := R.site x
    have hv : ‖b k z‖ ≤ Y := x.1.2.1.2.bounded _ hx k hd
    have hu : ‖fderiv ℝ (b k) z‖ ≤ Y := by
      rw [← norm_iteratedFDeriv_one]
      exact x.1.2.1.2.size _ hx k hd 1 (by norm_num)
    refine ⟨x.1.2.1.2.smooth _ hx k hd,?_,?_⟩
    · change ‖b k z‖ + ‖fderiv ℝ (b k) z‖ ≤ C.T x ^ 1
      rw [pow_one]; linarith
    rw [pow_one]
    exact (L.le_biggest (fun j => jetNorm (dbar (b j)) z) hk hd).trans
      (le_mul_of_one_le_left (C.nonneg x) ht)
  have he (o) : C.Has (fun x => L.objectAt (R.anchor x.1) (R.test x.1) i A p q o) := by
    rcases o with j|(_|t)
    · exact h.path_cap hb j.2
    · exact (h.path_cap hb le_rfl).exp (h.exp_cap le_rfl)
    cases t
    · exact h.side_cap hb A hq
    · exact h.side_cap hb A hp
  obtain ⟨k,hh⟩ := JetCover.Has.common he
  refine ⟨k,?_⟩
  filter_upwards [L.driftPackets_iff.mp (slab_iff.mp hh)] with a hh b hb z hz o
  have hm := hh b hb _ hz.1 _ hz.2 o
  change JetCap (Real.exp (L.realPath a b i z.re)) (L.baseJet b i (point z.re z.im)) (point z.re z.im) k _ at hm
  rwa [point_re_im] at hm
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Drifting.Profile
section -- module Hilbert16.Flags.Drifting.Strip
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open Defects
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {M A U ε : ℝ} {N : ℕ}
variable [l.NeBot] (H : L.Fixed M) {B Y C W T : ℝ}
include H in
lemma Fixed.drift_strip (hC : C ≤ W) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) (j : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ u, -B ≤ u → ∀ t, |t| ≤ C / L.rate a b j u →
    |L.phase a b j u t| ≤ Real.pi/2 → L.Strip M U ε N j t (fun k => L.realPath a b k u)
      (fun k => L.rate a b k u) (fun k => L.path a b k (point u t))
      (fun k p => L.sideRe a b k A p u t) := by
  let R := L.driftRay B W Y
  let w := fun a => C / R.D j a
  have h := L.drift_smooth B W Y
  have hw : Width (L.driftPackets B W Y) w (R.D j) := h.width C j
  have hc : L.DriftCover w := L.drift_cover hC j
  have hb := hc.controlled j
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
      filter_upwards [h.dep_dominant H hA hr Y U hw hb,(hc.taylor hr hw).filter_mono inf_le_left,
        hc.filter_mono inf_le_left] with p hp ht hz _ _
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
  exact L.driftPackets_iff.mp (slab_iff.mp (eventually_inf_principal.mp h₃))
include H in
theorem Fixed.drift_along (hi : i ≠ 0) (hC : C ≤ W) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → L.Along a b M A B C U ε N i T := by
  let R := L.driftRay B W Y
  have hd : ∀ᶠ p in L.driftPackets B W Y, ∀ r, L.dep r →
      R.F r p ≤ M * R.Z (L.child r) p ∧ R.Z (L.child r) p ≤ M * R.F r p := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · exact (H.real_bounds hr).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hr h).elim
  have hg := ((R.grows (prev i)).1.eventually_ge_atTop T).and
    (((R.grows i).2.1 _ (prev_lt hi)).eventually_ge_atTop T)
  have hs := eventually_all.mpr (H.drift_strip (B := B) (Y := Y) hC hA hN he)
  filter_upwards [L.drift_rates B W Y, L.driftPackets_iff.mp ((L.drift_smooth B W Y).adjacent_eight hi), L.driftPackets_iff.mp hd,
    L.driftPackets_iff.mp hg, (L.grows_anchorLog 0).eventually_ge_atTop 1,hs]
    with a ha hb hd hg hf hs b hh
  have h (j) (u) (hu : -B ≤ u) := (ha b hh u hu j).1
  have h' (j k) (hjk : k < j) (u) (hu : -B ≤ u) := (ha b hh u hu j).2 _ hjk
  have E : Track (Ici (-B)) M (L.realPath a b) i := by
    refine ⟨convex_Ici _,hi,by linarith [H.large],h,h',fun u hu => ?_⟩
    refine (hb b hh _ hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H.large ?_) ?_)
    · have hp := (h' _ _ (prev_lt hi) u hu).large
      exact le_trans (by norm_num) hp
    · change 0 ≤ L.rate a b (prev i) u
      linarith [(h (prev i) u hu).large,(h (prev i) u hu).lower]
  refine ⟨E,?_,hg b hh,fun r hr u hu => hd b hh u hu r hr,?_⟩
  · intro u hu
    refine le_trans ?_ (E.le (Fin.zero_le _) hu)
    rw [L.realPath_rule _ (hh.real ((sub_lt_self _ one_pos).trans_le hu))]
    simp only [realRule,L.zero_free,↓reduceIte, slow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hf
  intro j z hz
  have hp := (E.log j).speed_pos hz.1
  have hsector : |L.phase a b j z.re z.im| ≤ Real.pi/2 := by simpa only [phase,point_re_im] using hz.2.2
  have h₁ := hs j b hh _ hz.1 _ ((le_div_iff₀ hp).mpr hz.2.1) hsector
  simpa only [sideRe,point_re_im] using h₁
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Strip
section -- module Hilbert16.Flags.Drifting.Decay
noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {v z : ℂ} {A B U p q r : ℝ}
public def DriftDecay (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (A B U q r : ℝ) : Prop :=
  ∀ i z,L.FirstSector a b B 2 i z → 0 ≤ (L.sideFn a b i A q z).re → ∀ j ≤ i,L.dep j →
    L.Damped a b A B U r i z (jetNorm (dbar (b j)) z : ℂ)
lemma DriftDecay.base (h : L.DriftDecay a b A B U q r)
    (hz : L.FirstSector a b B 2 i z) (hq : 0 ≤ (L.sideFn a b i A q z).re) :
    L.Damped a b A B U r i z (L.baseJet b i z : ℂ) := by
  unfold baseJet
  rcases L.biggest_cases i (fun j => jetNorm (dbar (b j)) z) with he|⟨j,hj,hd,he⟩
  · rw [he,Complex.ofReal_zero]; exact .zero
  rw [he]; exact h i z hz hq j hj hd
lemma Damped.backstep {B' : ℝ} (h : L.Damped a b A B U r i z v) (hz : -B' ≤ z.re) :
    L.Damped a b A B' U r i z v := by
  cases h with
  | zero => exact .zero
  | junction k hk hs hc hb => exact .junction k hk ⟨hz,hs.2⟩ hc hb
  | cutoff k j s hk hs hd ho hl hm ha hn hb => exact .cutoff k j s hk ⟨hz,hs.2⟩ hd ho hl hm ha hn hb
public def DefectReserve (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (A B U r J : ℝ) (i : Fin (n+1)) : Prop :=
  ∀ z,L.FirstSector a b B 2 i z → ∀ v,L.Damped a b A B U r i z v →
    ∀ w, ‖w‖ ≤ Real.exp (J*L.realPath a b i z.re)*‖v‖ →
      L.Damped a b A B U (r/2) i z w ∧ ‖w‖ ≤ Real.exp (-(J*L.realPath a b i z.re))
private lemma reserve_zero {w : ℂ} {t : ℝ} (he : ‖w‖ ≤ Real.exp t * ‖(0:ℂ)‖) :
    L.Damped a b A B U (r/2) i z w ∧ ‖w‖ ≤ Real.exp (-t) := by
  have hh : w = 0 := by simpa using he
  subst w
  exact ⟨.zero,by simp only [norm_zero]; positivity⟩
private lemma absorb {w : ℂ} {t W : ℝ} (hw : t ≤ (r/2)*W) (hv : ‖v‖ ≤ Real.exp (-r*W))
    (he : ‖w‖ ≤ Real.exp t*‖v‖) : ‖w‖ ≤ Real.exp (-(r/2)*W) ∧ ‖w‖ ≤ Real.exp (-t) := by
  have hh := he.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
  rw [← Real.exp_add] at hh
  exact ⟨hh.trans (Real.exp_le_exp.mpr (by linarith)),hh.trans (Real.exp_le_exp.mpr (by linarith))⟩
lemma Comparisons.reserve {M K J : ℝ} (hj : j ≠ 0) (hr : 0 < r) (hJ : 0 ≤ J)
    (h : L.Comparisons a b M K A B 2 U r 1 1 1 0 (r/2) J j) :
    L.DefectReserve a b A B U r J (prev j) := by
  intro z hz v hv w he
  have hu : 0 ≤ L.reScale a b (prev j) z := by
    rw [reScale,Complex.exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hz.2.2))
  have hd (k) (hk : prev j ≤ k) (hs : L.FirstSector a b B 2 k z) (X W)
      (hd : L.DefectForm a b A U r 1 j k z X W) : J*L.realPath a b (prev j) z.re ≤ (r/2)*W :=
    (mul_le_mul_of_nonneg_left (by linarith) hJ).trans (h k hk z hs X W hd).growth
  cases hv with
  | zero => exact reserve_zero he
  | junction k hk hs hc hb =>
    have ht := hd _ hk.le hs _ _ (.junction (le_of_not_gt fun hj => hk.not_ge (le_prev hj)) hc)
    obtain ⟨hm,hh⟩ := absorb ht hb he
    exact ⟨.junction k hk hs hc hm,hh⟩
  | cutoff k j' s hk hs hd' ho hl hm ha hn hb =>
    have ht := hd _ hk hs _ _ (.cutoff j' s hd' ho hl hm ha (fun h => hn ((prev_lt hj).trans_le h)))
    obtain ⟨hv,hh⟩ := absorb ht hb he
    exact ⟨.cutoff k j' s hk hs hd' ho hl hm ha (fun h => (half_le_self hr.le).trans (hn h)) hv,hh⟩
theorem Fixed.drift_reserve [l.NeBot] {M W Y J : ℝ} (H : L.Fixed M)
    (hA : M ≤ A) (hU : 2 ≤ U) (hW : 2 ≤ W) (hr : 0 < r) (hJ : 0 ≤ J) (i : Fin (n+1)) :
    ∀ᶠ a in l,∀ b,L.Drifting a b B W Y → L.DefectReserve a b A B U r J i := by
  by_cases hi : i = Fin.last n
  · subst i
    refine Eventually.of_forall fun _ _ _ _ _ _ hv _ he => ?_
    cases hv with
    | zero => exact reserve_zero he
    | junction k hk => exact (hk.not_ge (Fin.le_last _)).elim
    | cutoff k j s hk _ _ hj => exact ((hk.trans_lt hj).not_ge (Fin.le_last _)).elim
  obtain ⟨j,hj,rfl⟩ : ∃ j ≠ 0,prev j = i := by
    have ht := lt_of_le_of_ne (Fin.le_last i) hi
    change i.val < n at ht
    exact ⟨⟨i.val+1,by omega⟩,by simp,Fin.ext (by simp [prev])⟩
  obtain ⟨K,N,hK⟩ := exists_request M 2 U r 1 hU hr
  obtain ⟨T,_,hT⟩ := hK.comparisons (L := L) (A := A) H.pos one_pos one_pos (le_refl 0) (half_pos hr) hJ
  filter_upwards [H.drift_along (B := B) (Y := Y) (T := T) hj hW hA hK.polynomial hr] with a ha b hb
  exact (hT (ha b hb)).reserve hj hr hJ
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Decay
section -- module Hilbert16.Flags.Drifting.Shape
noncomputable section
open Filter Asymptotics Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
  (L : Layout f l n) (B W Y : ℝ) {C A ε : ℝ}
theorem drift_slab (hC : C ≤ W) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ u, -B ≤ u → ∀ v, |v| ≤ C / L.rate a b i u →
      point u v ∈ L.driftWindow a b B W ∧ 0 < (L.path a b i (point u v)).re ∧
        ∀ j ≤ i, ContDiffAt ℝ 2 (L.path a b j) (point u v) := by
  let R := L.driftRay B W Y
  have h := L.drift_smooth B W Y
  have hw := h.width C i
  have hs := L.drift_cover (B := B) (Y := Y) hC i
  have hb := hs.controlled i
  have ha := h.no_poles hw hb
  have hp := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  have hh := L.driftPackets_iff.mp (slab_iff.mp (hs.and (hp.and ha)))
  filter_upwards [hh] with a ha b hb u hu v hv
  obtain ⟨hs,hp,ha⟩ := ha b hb u hu v hv
  exact ⟨hs,zero_lt_one.trans_le hp.1,L.path_smooth (fun j _ => hb.smooth _ hs j) ha⟩
theorem drift_shape (hC : C ≤ W) (hc : Real.pi/2 < C) (ha : 0 ≤ A)
    (he : 0 < ε) (U : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b (B+1) W Y → ∀ K ∈ Icc 2 U,
      L.ShapeGeometry a b i B C A K ε := by
  have h := L.drift_smooth (B+1) W Y
  have hs := L.drift_cover (B := B+1) (Y := Y) hC i
  have hd := L.driftPackets_iff.mp (h.side_segment hc (hs.controlled i) he ha U)
  filter_upwards [L.drift_slab (B+1) W Y hC i,hd,L.eventually_ready] with a hw hd ha b hb K hk
  refine ⟨fun u hu => hd b hb u hu K hk,?_,?_,?_⟩
  · intro u hu v hv
    have hp := hw b hb u hu v hv
    exact ⟨hp.2.1,fun j hj => (hp.2.2 j hj).of_le (by norm_num)⟩
  · exact fun u hu v hv => hb.symmetric _ (hw b hb u hu v hv).1
  exact fun u hu => (hb.rate_seam ha (by linarith) i).contDiffAt
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Shape
section -- module Hilbert16.Flags.OuterBand
open Filter Function Set Complex
open scoped Topology
noncomputable section
namespace Hilbert16.Flags
theorem SideInterval.thick_lower {θ F : ℝ → ℝ} {D W t : ℝ}
    (h : SideInterval θ F D W) (ht : 0 ≤ t) (hv : t ≤ sideHeight F + 8/W) :
    -24 ≤ F t := by
  have hh := hv.trans (h.clearance.2.trans h.good_right.2.2.2).le
  rcases le_total t (sideHeight F) with hlo | hlo
  · have hs := (h.toSideSegment.sign ⟨ht,by simpa only [min_self] using hh⟩).2
    exact (by norm_num : (-24:ℝ) ≤ 0).trans (le_of_not_gt (fun he => (hs.mp he).not_ge hlo))
  have he := (h.decrease h.good_right.2.1.le hh hlo).2
  have hw : 0 < W := by linarith [h.velocity]
  have hd := (le_div_iff₀ hw).mp (show t - sideHeight F ≤ 8/W by linarith)
  linarith only [h.toSideSegment.graph.2,he,hd]
namespace Layout
variable {α β : Type} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i : Fin (n+1)} {w : β → ℝ} {δ : ℝ}
theorem Ray.Smooth.outer_gain (h : R.Smooth) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (U C : ℝ) (hd : 0 < δ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc (K+δ) U, ∀ A A' : ℝ, A' ≤ A →
      C + (sample (R.side i A K) p).re ≤ (sample (R.side i A' K') p).re := by
  have hp : 0 < δ/(1+2*δ) := by positivity
  have hg := ((R.side_margin_grows i U).const_mul_atTop hp).eventually_ge_atTop (max 0 C)
  filter_upwards [h.side_margin hw hb U U,R.sector_fst.eventually hg] with p he hg K hk K' hk' A A' ha
  have hδ : δ ≤ K'-K := by linarith [hk'.1]
  have he := he _ hk _ ⟨by linarith,hk'.2⟩ A A' ha
  obtain ⟨hm,hc⟩ := max_le_iff.mp hg
  have hm := nonneg_of_mul_nonneg_right hm hp
  have hl : δ/(1+2*δ) ≤ (K'-K)/(1+2*(K'-K)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith only [mul_le_mul_of_nonneg_right hl hm,hc,he]
variable (L) (B M U : ℝ) {A A' : ℝ}
theorem thick_outer_domain (i : Fin (n+1)) (ha : 0 ≤ A') (haa : A' ≤ A) (hd : 0 < δ) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc (K+δ) U,
      CauchyGreen.closedTube (-B) (L.sideLevel a b i A K + thickness (L.velocity a b i)) ⊆
        L.domain a b i B 2 A' K' := by
  let R := L.forward (B+1) M
  let w := R.strip i 2
  have h := L.forward_smooth (B+1) M
  have hw := h.width 2 i
  have hb := L.forward_controlled hw
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  let P := fun a b s => ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc (K+δ) U,
    32 + (L.sideFn a b i A K s).re ≤ (L.sideFn a b i A' K' s).re
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) :=
    (h.outer_gain hw hb U 32 hd).mono fun _ h K hk K' hk' => h K hk K' hk' A A' haa
  filter_upwards [L.holomorphic_geometry i B M U hc (ha.trans haa) one_pos,
    L.holomorphic_geometry i B M U hc ha one_pos,L.forward_band_geometry i B M U (ha.trans haa),
    L.packets_sector B M hp] with a hi ho hb hp b htest K hk K' hk' z hz
  have hi := hi b htest K hk
  have ho := ho b htest K' ⟨by linarith [hk.1,hk'.1],hk'.2⟩
  have hb := hb b htest K hk 1
  obtain ⟨henv,harg,_⟩ := hb.thick_sector hz
  have he := hp b htest z ⟨hz.1,henv.2.le⟩ harg K hk K' hk'
  have hm : -24 ≤ L.sideRe a b i A K z.re |z.im| :=
    (hb.segment _ hz.1).thick_lower (abs_nonneg _) hz.2
  rw [hi.even hz.1 henv.2.le,sideRe,point_re_im] at hm
  have ht := (ho.sign hz.1 (show |z.im| ≤ min 2 2 / L.rate a b i z.re by
    simpa only [min_self] using henv.2.le)).1
  rw [sideRe,point_re_im] at ht
  rw [ho.domain_eq]
  exact ⟨hz.1,ht.mp (by linarith)⟩
end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.OuterBand
section -- module Hilbert16.Flags.Drifting.Band
noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
  (i : Fin (n+1)) (B A K : ℝ)
public structure BandScope : Prop where
  shape : L.ShapeGeometry a b i B 2 A K 1
  rate : ∀ u, -(B+1) ≤ u → AnalyticAt ℝ (L.rate a b i) u
  interval : ∀ u, -(B+1) ≤ u → SideInterval (L.phase a b i u) (L.sideRe a b i A K u)
    (L.rate a b i u) (L.velocity a b i u)
  regular : ∀ z ∈ L.angularStrip a b i (B+1) 2,
    ContDiffAt ℝ 2 (L.path a b i) z ∧ ContDiffAt ℝ 2 (L.sideFn a b i A K) z
  symm : ∀ z ∈ L.angularStrip a b i (B+1) 2,
    L.path a b i (conj z) = conj (L.path a b i z) ∧ L.sideFn a b i A K (conj z) = conj (L.sideFn a b i A K z)
  size : ∀ z ∈ L.angularStrip a b i (B+1) 2,
    4 ≤ (L.path a b i z).re ∧ L.realPath a b i z.re - 1 ≤ (L.path a b i z).re
  upper : ∀ z ∈ L.angularStrip a b i (B+1) 2, |(L.path a b i z).im| ≤ Real.pi/2 →
    (L.sideFn a b i A K z).re ≤ Real.exp (L.path a b i z).re
  grows : Tendsto (L.realPath a b i) atTop atTop
variable {A K} (W Y U : ℝ)
theorem drift_scope [l.NeBot] (hW : 2 ≤ W) (ha : 0 ≤ A) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b (B+1) W Y → ∀ K ∈ Icc 2 U,
      L.BandScope a b i B A K := by
  let R := L.driftRay (B+1) W Y
  let w := R.strip i 2
  have h := L.drift_smooth (B+1) W Y
  have hw := h.width 2 i
  have hb := (L.drift_cover (Y := Y) (B := B+1) hW i).controlled i
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hseg := L.driftPackets_iff.mp (h.side_interval hb ha U)
  have he := (h.angular i hw hb).value
  have hsize := L.driftPackets_iff.mp (slab_iff.mp ((he.norm_bounds (R.grows i).1 hw 4).and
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
  have hupper := L.driftPackets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hu))
  filter_upwards [L.drift_shape B W Y hW hc ha one_pos U i,L.drift_rates (B+1) W Y,
    L.drift_slab (B+1) W Y hW i,L.eventually_ready,hseg,hsize,hupper] with a hg hr hs ha hseg hsize hupper b hb K hk
  have hd (z : ℂ) (hz : z ∈ L.angularStrip a b i (B+1) 2) :
      z ∈ L.driftWindow a b (B+1) W ∧ 0 < (L.path a b i z).re ∧
        ∀ j ≤ i, ContDiffAt ℝ 2 (L.path a b j) z := by
    simpa only [point_re_im] using hs b hb _ hz.1 _ hz.2
  refine ⟨hg b hb K hk,fun u hu => hb.rate_seam ha (by linarith) i,fun u hu => hseg b hb u hu K hk,
    ?_,?_,?_,?_,PointRate.grows (fun u hu => (hr b hb u hu i).1)⟩
  · intro z hz
    obtain ⟨_,hp,hh⟩ := hd z hz
    exact ⟨hh i le_rfl,L.sideFn_smooth hh hp A K⟩
  · intro z hz
    obtain ⟨hh,hp,_⟩ := hd z hz
    exact ⟨L.path_conj a (hb.symmetric z hh) i,L.sideFn_conj a (hb.symmetric z hh) hp A K⟩
  · intro s hs
    have he := hsize b hb s.re hs.1 s.im hs.2
    have h1 : 4 ≤ (L.path a b i (point s.re s.im)).re := he.1.1
    have h2 : -1 < (L.path a b i (point s.re s.im)).re - L.realPath a b i s.re := he.2
    rw [point_re_im] at h1 h2
    exact ⟨h1,by linarith⟩
  intro s hs hp
  have hp' : |(L.path a b i (point s.re s.im)).im| ≤ Real.pi/2 := by simpa using hp
  have hh := hupper b hb s.re hs.1 s.im hs.2 hp' K hk
  change (L.sideFn a b i A K (point s.re s.im)).re ≤ Real.exp (L.path a b i (point s.re s.im)).re at hh
  rwa [point_re_im] at hh
variable {L a b i B}
lemma envelope_closed : envelope (-B) (L.rate a b i) ⊆ L.angularStrip a b i (B+1) 2 :=
  fun _ hz => ⟨by linarith [hz.1],hz.2.le⟩
namespace BandScope
variable (h : L.BandScope a b i B A K)
include h
lemma large {u} (hu : -(B+1) ≤ u) : 4 ≤ L.rate a b i u := by
  simpa only [mul_one] using (h.interval u hu).large
lemma geometry {m : ℕ} (hm : m ≤ 2) : L.pathBandGeometry a b i B A K m := by
  refine ⟨fun u hu => (h.rate u (by linarith)).continuousAt,fun u hu => h.large (by linarith),
    fun u hu => h.interval u (by linarith),?_,?_,fun z hz => h.symm z (envelope_closed hz),?_,
    fun z hz => h.upper z (envelope_closed hz),?_⟩
  · exact fun z hz => (h.regular z (envelope_closed hz)).1.of_le (by exact_mod_cast hm)
  · exact fun z hz => (h.regular z (envelope_closed hz)).2.of_le (by exact_mod_cast hm)
  · intro s hs
    linarith [(h.size s (envelope_closed hs)).1,Real.add_one_le_exp (L.path a b i s).re]
  intro t
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.grows.eventually_ge_atTop (t+1))
  exact ⟨T,fun s hs hR => by linarith [(h.size s (envelope_closed hs)).2,hT _ hR]⟩
end BandScope
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Drifting.Band
end
namespace H16_SM
open scoped Classical Topology
public def m13 : Prop := type_of% @Hilbert16.CauchyGreen.JetCap.zero
end H16_SM
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := H16CutA → H16_SM.m13
def H2 : Prop := H16CutA → H16_SM.m1 → H16_SM.m2 → H16_SM.m5 → H16_SM.m6 → H16_SM.m7 → H16_SM.m8 → H16_SM.m9 → H16_SM.m10 → H16_SM.m11 → H16_SM.m12 → H16_SM.m13 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 => h2 hc a1 a2 a5 a6 a7 a8 a9 a10 a11 a12 (h1 hc)
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
