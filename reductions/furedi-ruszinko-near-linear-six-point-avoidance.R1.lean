import OMAStatements.S_furedi_ruszinko_near_linear_six_point_avoidance

/-!
The six-point pattern, cubic products and two ternary tests
===========================================================

Füredi and Ruszinkó, arXiv 1103.1691, after Conjecture 2.4.
Proposal by @eugenewang5425, statement credit @cenyejinxi. Thanks to
@isaiahadams7 for the lower-bound interface, @Harry-Jing for the earlier
construction notes and @sunidhiashtekar for the ternary perspective.
Mathematics and Lean here by Astra (OpenAI Codex), computing resources
from @JohnnyHBomb.

Unconditional bounds in ZHex
-----------------------------

* all_intervals proves, for every N ≥ 1,

    r(N) ≥ N^(3/4) exp(−(4/3) sqrt(log N)) / (4 · 8^6).

  This replaces 2 in the estimate quoted in the statement by 4/3.
  uniform_improved gives the sharper bound for N ≥ 2^128, with
  t = sqrt(log N / (8 log 2)),

    r(N) ≥ N^(3/4) exp(−sqrt(2 log 2 · log N)) / (2t · 6^6 · exp(2)).

  three_quarters also gives the exponent result by a different choice
  of parameters. These do not settle the near-linear question.

* See Vajpeyi, arXiv 2612.42094, Theorem 1.8 and Problems 13.1, 13.3, for
  the cubic twist of the norm graph and the higher dimensional problem.
  We use the square field of any prime p > 3, and a single Behrend sphere
  for the two blocks of k digits. Each word contributes p^4 points. The
  resulting free_parameter bound is

    2 k m^2 r(N) ≥ m^(2k) p^4   if (2m)^k ≤ p and (3p)^8 ≤ N.

  Choose the prime from N before rounding the radix, using Bertrand.
  round_loss accounts for the latter choice, and round_dimension handles
  the integer optimization. For intermediate sizes use two digits per
  block, and below 24^8 even one point suffices for all_intervals.

Two finite questions in place of the near-linear estimate
---------------------------------------------------------

Take a progression-free alphabet in each coordinate, and keep all
representatives below p/4. For six rows with equal opposite pair sums
and equal alternate triple sums, let x,y,z be the three differences of
opposite pairs. The object to control is the vector P of coordinatewise
products xyz. Ignore every tuple with nonzero sum of entries of P.
In each test we allow ALL remaining P in up to p+1 projective directions.
The alphabet, set of rows and directions may differ between tests.

* paired_zero and ternary_split show how to separate the cases. In the
  first varying coordinate, all three differences are nonzero. The short
  representatives are genuine integer differences summing to zero. Their
  lowest ternary orders either all agree, or exactly two tie for lowest.
  Modulo 3 after removing the common power of 3, the triples are then
  all equal and nonzero, or a permutation of 0,1,−1. Thus at the first
  varying digit the six rows split 3+3 or 2+2+2. In the latter test we
  need only examine tuples with the closest pair first, by put_first.

* joint_powers translates and intersects independent witnesses. Both
  branch conditions depend only on differences. The intersection has
  at least p^(d−2) rows. One cubic check selects zero sum by signed_cube.
  The two cones together have fewer than p^3 vectors. avoid_cone compresses
  these to two linear outputs without killing a nonzero vector, via
  a maximal subspace disjoint from the punctured cone. full_cone shows
  why the strict threshold in this compression lemma matters.

* A zero product in each coordinate forces a constant tuple by the
  progression-free condition. twisted_graph adds two free field entries
  per check using a binary anisotropic quadratic form. Thus for p admitting
  a square root of −3, one successful pair of tests gives

    r(N) ≥ (p^(d+4))^l   whenever N ≥ ((3p)^(d+9))^l.

  Fitting d and then p proves the requested implication for all large N.

* Conversely necessity proves both tests from the original statement.
  Thin by a sphere to exclude repeated-point degeneracies, take powers
  of a short interval alphabet, and use the zero cone. The equivalence
  leaves two open finite construction problems.
-/

namespace OMA.R_furedi_ruszinko_near_linear_six_point_avoidance_R1

open OMA.S_furedi_ruszinko_near_linear_six_point_avoidance
open Finset

namespace ZHex

theorem no_ratio {F : Type} [Field F] {t : F} (ht : ∀ z : F, z^2 ≠ t)
    {x y : F} (h : x^2 = t*y^2) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    simpa using h
  · exact False.elim (ht (x/y) (by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]))

theorem no_triangle {F : Type} [Field F] {t s : F}
    (ht : ∀ z : F, z^2 ≠ t) (hs : s^2 = -3) (hs' : s ≠ 0)
    {x y u v : F} (eq1 : x^2 - t*y^2 = u^2 - t*v^2)
    (eq2 : x^2 - t*y^2 = (x+u)^2 - t*(y+v)^2) : x = 0 ∧ y = 0 := by
  have h : 2*(x*u-t*y*v) = -(x^2-t*y^2) := by
    linear_combination eq1 - eq2
  have e : (s*(x^2-t*y^2))^2 = t * (2*(x*v-y*u))^2 := by
    rw [mul_pow,hs]
    have a : (2*(x*u-t*y*v))^2 = (x^2-t*y^2)^2 := by rw [h,neg_sq]
    linear_combination -a - 4*(x^2-t*y^2)*eq1
  exact no_ratio ht (sub_eq_zero.mp ((mul_eq_zero.mp (no_ratio ht e).1).resolve_left hs'))

theorem quad_balance {F : Type} [Field F] (x x' y y' z z' : F) (h1 : x+x' = y+y') (h2 : x+x' = z+z')
    (h3 : x+y+z = x'+y'+z') :
    x^2+y^2+z^2 = x'^2+y'^2+z'^2 := by
  linear_combination (x+x')*h3 - (y-y')*h1 - (z-z')*h2

theorem cube_balance {F : Type} [Field F] (x x' y y' z z' : F) (h1 : x+x' = y+y') (h2 : x+x' = z+z')
    (h3 : x+y+z = x'+y'+z')
    (h4 : x^3+y^3+z^3 = x'^3+y'^3+z'^3) :
    3 * (x-x') * (y-y') * (z-z') = 0 := by
  have a : (x-x') + (y-y') = -(z-z') := by linear_combination h3
  have e : (x-x')^3 + (y-y')^3 + (z-z')^3 = 0 := by
    linear_combination 4*h4 - 3*(x+x')^2*h3 + 3*(y-y')*((x+x')+(y+y'))*h1 +
      3*(z-z')*((x+x')+(z+z'))*h2
  linear_combination e - ((x-x')^2 + (y-y')^2 + (z-z')^2 -
    (x-x')*(y-y') - (x-x')*(z-z') - (y-y')*(z-z'))*a


theorem double_cancel {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {x y : F} (h : x+x = y+y) : x = y :=
  mul_left_cancel₀ h2 (show 2*x = 2*y by simpa [two_mul] using h)

theorem compare_norm {F : Type} [Field F] {t x x' y y' u u' v v' : F}
    (h1 : x+x' = u+u') (h2 : y+y' = v+v')
    (h : (x^2-t*y^2)+(x'^2-t*y'^2) = (u^2-t*v^2)+(u'^2-t*v'^2)) :
    (x-x')^2 - t*(y-y')^2 = (u-u')^2 - t*(v-v')^2 := by
  linear_combination 2*h - (x+x'+u+u')*h1 + t*(y+y'+v+v')*h2

theorem two_coordinates {F : Type} [Field F] {t s : F}
    (ht : ∀ z : F, z^2 ≠ t) (hs : s^2 = -3) (hs' : s ≠ 0)
    {x x' y y' z z' a a' b b' c c' : F}
    (h1 : x+x'=y+y') (h2 : x+x'=z+z') (h3 : x+y+z=x'+y'+z')
    (k1 : a+a'=b+b') (k2 : a+a'=c+c') (k3 : a+b+c=a'+b'+c')
    (u : (x^2-t*a^2)+(x'^2-t*a'^2) = (y^2-t*b^2)+(y'^2-t*b'^2))
    (v : (x^2-t*a^2)+(x'^2-t*a'^2) = (z^2-t*c^2)+(z'^2-t*c'^2)) :
    x = x' ∧ a = a' := by
  have h4 : z-z' = -((x-x')+(y-y')) := by linear_combination h3
  have k4 : c-c' = -((a-a')+(b-b')) := by linear_combination k3
  have e := compare_norm h2 k2 v
  rw [h4,k4,neg_sq,neg_sq] at e
  obtain ⟨e1,e2⟩ := no_triangle ht hs hs' (compare_norm h1 k1 u) e
  exact ⟨sub_eq_zero.mp e1,sub_eq_zero.mp e2⟩

theorem peel_check {F : Type} [Field F] (t : F)
    {x x' y y' z z' a a' b b' c c' i i' j j' k k' : F}
    (h1 : x+x'=y+y') (h2 : x+x'=z+z') (h3 : x+y+z=x'+y'+z')
    (k1 : a+a'=b+b') (k2 : a+a'=c+c') (k3 : a+b+c=a'+b'+c')
    (u : (x^2-t*a^2+i)+(y^2-t*b^2+j)+(z^2-t*c^2+k) =
      (x'^2-t*a'^2+i')+(y'^2-t*b'^2+j')+(z'^2-t*c'^2+k')) :
    i+j+k=i'+j'+k' := by
  linear_combination u - quad_balance _ _ _ _ _ _ h1 h2 h3 +
    t * quad_balance _ _ _ _ _ _ k1 k2 k3

theorem odd_zmod {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  constructor
  · simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega))
  · simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)

end ZHex

namespace ZHex

theorem twisted_graph {F : Type} [Field F] {X ι κ : Type}
    (hn2 : (2:F) ≠ 0) (hn3 : (3:F) ≠ 0) {t s : F} (ht : ∀ z : F, z^2 ≠ t) (hs : s^2 = -3)
    (f : X → ι → F) (g : X → κ → F)
    (hinj : Function.Injective f)
    (hf : ∀ a a' b b' c c' : X,
      f a + f a' = f b + f b' → f a + f a' = f c + f c' →
      f a + f b + f c = f a' + f b' + f c' →
      g a + g b + g c = g a' + g b' + g c' → a = a') :
    ∃ H : (X × (κ → F) × (κ → F)) → ι ⊕ (κ ⊕ (κ ⊕ κ)) → F,
      ∀ a a' b b' c c' : X × (κ → F) × (κ → F),
      H a + H a' = H b + H b' → H a + H a' = H c + H c' →
      H a + H b + H c = H a' + H b' + H c' → a = a' := by
  let H : (X × (κ → F) × (κ → F)) → ι ⊕ (κ ⊕ (κ ⊕ κ)) → F := fun w =>
    Sum.elim (f w.1) (Sum.elim w.2.1 (Sum.elim w.2.2
      (fun i => (w.2.1 i)^2 - t*(w.2.2 i)^2 + g w.1 i)))
  refine ⟨H,?_⟩
  intro a a' b b' c c' h1 h2 h3
  have r1 : f a.1 + f a'.1 = f b.1 + f b'.1 :=
    funext (fun i => congrFun h1 (Sum.inl i))
  have r2 : f a.1 + f a'.1 = f c.1 + f c'.1 :=
    funext (fun i => congrFun h2 (Sum.inl i))
  have r3 : f a.1 + f b.1 + f c.1 = f a'.1 + f b'.1 + f c'.1 :=
    funext (fun i => congrFun h3 (Sum.inl i))
  have rs : s ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),eq_neg_iff_add_eq_zero,zero_add] at hs
    exact hn3 hs
  have U : ∀ i, (a.2.1 i+a'.2.1 i=b.2.1 i+b'.2.1 i) ∧
      (a.2.1 i+a'.2.1 i=c.2.1 i+c'.2.1 i) ∧
      (a.2.1 i+b.2.1 i+c.2.1 i=a'.2.1 i+b'.2.1 i+c'.2.1 i) :=
    fun i => ⟨congrFun h1 (.inr (.inl i)),congrFun h2 (.inr (.inl i)),congrFun h3 (.inr (.inl i))⟩
  have V : ∀ i, (a.2.2 i+a'.2.2 i=b.2.2 i+b'.2.2 i) ∧
      (a.2.2 i+a'.2.2 i=c.2.2 i+c'.2.2 i) ∧
      (a.2.2 i+b.2.2 i+c.2.2 i=a'.2.2 i+b'.2.2 i+c'.2.2 i) :=
    fun i => ⟨congrFun h1 (.inr (.inr (.inl i))),congrFun h2 (.inr (.inr (.inl i))),
      congrFun h3 (.inr (.inr (.inl i)))⟩
  have r4 : g a.1 + g b.1 + g c.1 = g a'.1 + g b'.1 + g c'.1 := by
    funext i
    obtain ⟨u1,u2,u3⟩ := U i
    obtain ⟨v1,v2,v3⟩ := V i
    exact peel_check t u1 u2 u3 v1 v2 v3
      (i := g a.1 i) (j := g b.1 i) (k := g c.1 i)
      (i' := g a'.1 i) (j' := g b'.1 i) (k' := g c'.1 i)
      (congrFun h3 (.inr (.inr (.inr i))))
  have ea := hf _ _ _ _ _ _ r1 r2 r3 r4
  have eb := hf b.1 b'.1 a.1 a'.1 c.1 c'.1 r1.symm (r1.symm.trans r2)
    (by rw [add_comm (f b.1),add_comm (f b'.1)]; exact r3)
    (by rw [add_comm (g b.1),add_comm (g b'.1)]; exact r4)
  have ec := hf c.1 c'.1 a.1 a'.1 b.1 b'.1 r2.symm (r2.symm.trans r1)
    (by rw [add_assoc,add_comm (f c.1),add_assoc (f c'.1),add_comm (f c'.1)]; exact r3)
    (by rw [add_assoc,add_comm (g c.1),add_assoc (g c'.1),add_comm (g c'.1)]; exact r4)
  have ef : ∀ i, a.2.1 i = a'.2.1 i ∧ a.2.2 i = a'.2.2 i := by
    intro i
    obtain ⟨u1,u2,u3⟩ := U i
    obtain ⟨v1,v2,v3⟩ := V i
    refine two_coordinates ht hs rs u1 u2 u3 v1 v2 v3 ?_ ?_
    · have e := congrFun h1 (.inr (.inr (.inr i)))
      simp only [Pi.add_apply,H,Sum.elim_inr,ea,eb] at e
      have e' : g a'.1 i = g b'.1 i := by
        have e0 : f a'.1 = f b'.1 := by
          funext j
          have h5 := congrFun r1 j
          simp only [Pi.add_apply,ea,eb] at h5
          exact double_cancel hn2 h5
        rw [hinj e0]
      rw [e'] at e
      linear_combination e
    · have e := congrFun h2 (.inr (.inr (.inr i)))
      simp only [Pi.add_apply,H,Sum.elim_inr,ea,ec] at e
      have e' : g a'.1 i = g c'.1 i := by
        have e0 : f a'.1 = f c'.1 := by
          funext j
          have h5 := congrFun r2 j
          simp only [Pi.add_apply,ea,ec] at h5
          exact double_cancel hn2 h5
        rw [hinj e0]
      rw [e'] at e
      linear_combination e
  exact Prod.ext ea (Prod.ext (funext (fun i => (ef i).1)) (funext (fun i => (ef i).2)))

end ZHex

namespace ZHex

theorem pack_bound {d n : ℕ} {x : Fin n → ℕ} (h : ∀ i, x i < d) :
    Behrend.map d x < d^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (x := x ∘ Fin.succ) (fun i => h i.succ)
    rw [Behrend.map_succ',pow_succ]
    have h2 := Nat.mul_le_mul_right d h1
    rw [Nat.succ_mul] at h2
    have := h 0
    omega

theorem pack_eq {X ι : Type} [Fintype ι] {p : ℕ} [NeZero p]
    (f : X → ι → ZMod p) (e : Fin (Fintype.card ι) ≃ ι)
    (x y z u v w : X)
    (h : Behrend.map (3*p) (fun i => (f x (e i)).val) +
        Behrend.map (3*p) (fun i => (f y (e i)).val) +
        Behrend.map (3*p) (fun i => (f z (e i)).val) =
      Behrend.map (3*p) (fun i => (f u (e i)).val) +
        Behrend.map (3*p) (fun i => (f v (e i)).val) +
        Behrend.map (3*p) (fun i => (f w (e i)).val)) :
    f x + f y + f z = f u + f v + f w := by
  rw [← map_add,← map_add,← map_add,← map_add] at h
  have b : ∀ a b c : X, ∀ i, (f a (e i)).val + (f b (e i)).val + (f c (e i)).val < 3*p := by
    intro a b c i
    have := ZMod.val_lt (f a (e i))
    have := ZMod.val_lt (f b (e i))
    have := ZMod.val_lt (f c (e i))
    omega
  have q : (fun i => (f x (e i)).val) + (fun i => (f y (e i)).val) + (fun i => (f z (e i)).val) =
    (fun i => (f u (e i)).val) + (fun i => (f v (e i)).val) + (fun i => (f w (e i)).val) := Behrend.map_injOn
    (b x y z) (b u v w) h
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  have r := congrArg (fun m : ℕ => (m : ZMod p)) (congrFun q i)
  simpa only [Pi.add_apply,Nat.cast_add,ZMod.natCast_zmod_val] using r

theorem six_to_balance {A : Finset ℤ} (h : ContainsSixPoints A) :
    ∃ x ∈ A, ∃ x' ∈ A, ∃ y ∈ A, ∃ y' ∈ A, ∃ z ∈ A, ∃ z' ∈ A,
      x+x'=y+y' ∧ x+x'=z+z' ∧ x+y+z=x'+y'+z' ∧ x ≠ x' := by
  obtain ⟨c,u,v,hne,ha⟩ := h
  have e : c+u ≠ c-u := fun h => (List.nodup_cons.mp hne).1 (by rw [h]; simp)
  exact ⟨c+u,ha _ (by simp [sixPoints]),c-u,ha _ (by simp [sixPoints]),
    c+v,ha _ (by simp [sixPoints]),c-v,ha _ (by simp [sixPoints]),
    c-(u+v),ha _ (by simp [sixPoints]),c+(u+v),ha _ (by simp [sixPoints]),
    by omega,by omega,by omega,e⟩

theorem lower {N : ℕ} {A : Finset ℤ} (hs : A ⊆ Icc 1 (N : ℤ)) (hf : ¬ ContainsSixPoints A) :
    A.card ≤ r N := by
  unfold r
  refine le_csSup (show BddAbove _ from ⟨N,?_⟩) ⟨A,hs,hf,rfl⟩
  rintro k ⟨B,hB,_,rfl⟩
  simpa using card_le_card hB


theorem pack {p : ℕ} [NeZero p] {X ι : Type} [Fintype X] [Fintype ι]
    (f : X → ι → ZMod p)
    (hf : ∀ a a' b b' c c' : X,
      f a + f a' = f b + f b' → f a + f a' = f c + f c' →
      f a + f b + f c = f a' + f b' + f c' → a = a') {N : ℕ} (hn : (3*p)^Fintype.card ι ≤ N) :
    Fintype.card X ≤ r N := by
  classical
  let e := (Fintype.equivFin ι).symm
  let M := fun x => Behrend.map (3*p) (fun i => (f x (e i)).val)
  let E : X → ℤ := fun x => M x + (1 : ℤ)
  have h3 : ∀ a b c u v w, E a + E b + E c = E u + E v + E w →
      f a + f b + f c = f u + f v + f w := by
    intro a b c u v w h
    apply pack_eq f e
    change M a + M b + M c = M u + M v + M w
    unfold E at h
    omega
  have h2 : ∀ a b u v, E a + E b = E u + E v → f a + f b = f u + f v :=
    fun a b u v h => add_right_cancel (h3 a b a u v a (congrArg (· + E a) h))
  have inj : Function.Injective E := by
    intro a b h
    exact hf a b a b a b rfl rfl (h3 a a a b b b (by rw [h]))
  have card : (univ.image E).card = Fintype.card X := by
    rw [card_image_of_injective _ inj,card_univ]
  rw [← card]
  apply lower
  · intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    have hm : M a < N := (pack_bound (d := 3*p) (x := fun i => (f a (e i)).val)
      (fun i => by have := ZMod.val_lt (f a (e i)); omega)).trans_le hn
    rw [mem_Icc]
    unfold E
    omega
  · intro h
    obtain ⟨x,hx,x',hx',y,hy,y',hy',z,hz,z',hz',h1,h1',h4,he⟩ := six_to_balance h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨a',_,rfl⟩ := mem_image.mp hx'
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨b',_,rfl⟩ := mem_image.mp hy'
    obtain ⟨c,_,rfl⟩ := mem_image.mp hz
    obtain ⟨c',_,rfl⟩ := mem_image.mp hz'
    exact he (congrArg E (hf a a' b b' c c' (h2 _ _ _ _ h1) (h2 _ _ _ _ h1')
      (h3 _ _ _ _ _ _ h4)))

theorem repeat_pack {p : ℕ} [NeZero p] {X ι : Type} [Fintype X] [Fintype ι]
    (f : X → ι → ZMod p)
    (hf : ∀ a a' b b' c c' : X,
      f a + f a' = f b + f b' → f a + f a' = f c + f c' →
      f a + f b + f c = f a' + f b' + f c' → a = a') (k N : ℕ) (hn : ((3*p)^Fintype.card ι)^k ≤ N) :
    (Fintype.card X)^k ≤ r N := by
  let F : (Fin k → X) → Fin k × ι → ZMod p := fun x i => f (x i.1) i.2
  have h : Fintype.card (Fin k → X) = (Fintype.card X)^k := by
    rw [Fintype.card_fun,Fintype.card_fin]
  rw [← h]
  refine pack F ?_ ?_
  · intro a a' b b' c c' h1 h2 h3
    exact funext (fun i => hf (a i) (a' i) (b i) (b' i) (c i) (c' i)
      (funext (fun j => congrFun h1 (i,j))) (funext (fun j => congrFun h2 (i,j)))
      (funext (fun j => congrFun h3 (i,j))))
  · rwa [Fintype.card_prod,Fintype.card_fin,mul_comm k,pow_mul]

end ZHex

namespace ZHex

theorem exponent_of_powers {B R : ℕ} {a : ℝ} (ha : 0 ≤ a) (hb : 1 < B)
    (hr : (B : ℝ)^a < R) (h : ∀ k N : ℕ, B^k ≤ N → R^k ≤ r N) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ)^a ≤ (r N : ℝ) := by
  have hbp : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hba := Real.rpow_pos_of_pos hbp a
  have h1 : 1 < (R : ℝ) / (B : ℝ)^a := (one_lt_div hba).mpr hr
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((B : ℝ)^a) h1
  refine ⟨B^m,?_⟩
  intro N hn
  let k := Nat.log B N
  have hl : m ≤ k := Nat.le_log_of_pow_le hb hn
  have hp : 0 < N := lt_of_lt_of_le (pow_pos (by omega) m) hn
  have hu : (N : ℝ) ≤ (B : ℝ)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self hb N).le
  have hi : (B : ℝ)^a < ((R : ℝ)/(B : ℝ)^a)^k :=
    hm.trans_le (pow_le_pow_right₀ h1.le hl)
  rw [div_pow,lt_div_iff₀ (pow_pos hba k)] at hi
  calc
    _ ≤ ((B : ℝ)^(k+1))^a := Real.rpow_le_rpow (by positivity) hu ha
    _ = (B : ℝ)^a * ((B : ℝ)^a)^k := by
      rw [← Real.rpow_natCast_mul hbp.le,mul_comm _ a,Real.rpow_mul_natCast hbp.le,pow_succ']
    _ ≤ (R : ℝ)^k := hi.le
    _ ≤ _ := by exact_mod_cast h k N (Nat.pow_log_le_self B hp.ne')

theorem extend_rate {a b : ℝ} (h : b ≤ a)
    (ha : ∃ n : ℕ, ∀ N : ℕ, n ≤ N → (N : ℝ)^a ≤ (r N : ℝ)) :
    ∃ n : ℕ, ∀ N : ℕ, n ≤ N → (N : ℝ)^b ≤ (r N : ℝ) := by
  obtain ⟨n,hn⟩ := ha
  refine ⟨n+1,fun N hN => ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N) h).trans (hn N (by omega))

theorem build_power {p : ℕ} [Fact p.Prime] {X ι κ : Type}
    (hp : 3 < p) {t s : ZMod p} (ht : ∀ z : ZMod p, z^2 ≠ t) (hs : s^2 = -3)
    (f : X → ι → ZMod p) (g : X → κ → ZMod p)
    (hinj : Function.Injective f)
    (hf : ∀ a a' b b' c c' : X,
      f a + f a' = f b + f b' → f a + f a' = f c + f c' →
      f a + f b + f c = f a' + f b' + f c' →
      g a + g b + g c = g a' + g b' + g c' → a = a')
    [Fintype X] [Fintype ι] [Fintype κ] (k N : ℕ)
    (hN : ((3*p)^(Fintype.card ι + 3*Fintype.card κ))^k ≤ N) :
    (Fintype.card X * p^(2*Fintype.card κ))^k ≤ r N := by
  classical
  obtain ⟨H,hH⟩ := twisted_graph (odd_zmod hp).1 (odd_zmod hp).2 ht hs f g hinj hf
  have h1 : Fintype.card (X × (κ → ZMod p) × (κ → ZMod p)) =
      Fintype.card X * p^(2*Fintype.card κ) := by
    simp [ZMod.card,two_mul,pow_add]
  rw [← h1]
  apply repeat_pack H hH k N
  have h2 : Fintype.card (ι ⊕ (κ ⊕ (κ ⊕ κ))) =
      Fintype.card ι + 3*Fintype.card κ := by
    simp only [Fintype.card_sum]
    omega
  rwa [h2]

theorem build_rate {p : ℕ} [Fact p.Prime] {X ι κ : Type}
    (hp : 3 < p) {t s : ZMod p} (ht : ∀ z : ZMod p, z^2 ≠ t) (hs : s^2 = -3)
    (f : X → ι → ZMod p) (g : X → κ → ZMod p)
    (hinj : Function.Injective f)
    (hf : ∀ a a' b b' c c' : X,
      f a + f a' = f b + f b' → f a + f a' = f c + f c' →
      f a + f b + f c = f a' + f b' + f c' →
      g a + g b + g c = g a' + g b' + g c' → a = a')
    [Fintype X] [Fintype ι] [Fintype κ] {a : ℝ} (ha : 0 ≤ a)
    (hpos : 0 < Fintype.card ι + 3*Fintype.card κ)
    (hsize : (((3*p)^(Fintype.card ι + 3*Fintype.card κ) : ℕ) : ℝ)^a <
      ((Fintype.card X * p^(2*Fintype.card κ) : ℕ) : ℝ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ)^a ≤ (r N : ℝ) :=
  exponent_of_powers ha (one_lt_pow₀ (by omega : 1 < 3*p) hpos.ne') hsize
    (build_power hp ht hs f g hinj hf)

end ZHex

namespace ZHex

theorem nonsquare {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∃ t : ZMod p, ∀ z : ZMod p, z^2 ≠ t := by
  by_contra! h
  have inj : Function.Injective (fun z : ZMod p => z^2) :=
    Finite.injective_iff_surjective.mpr h
  have e : (1 : ZMod p) = -1 := inj (by simp)
  exact (odd_zmod hp).1 (by linear_combination e)

theorem available (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 3 < p ∧ ∃ s t : ZMod p,
      s^2 = -3 ∧ ∀ z : ZMod p, z^2 ≠ t := by
  let m := (n+3).factorial
  have hm : 0 < m := Nat.factorial_pos _
  let p := (3*m^2+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by nlinarith)
  have h1 : p ∣ 3*m^2+1 := Nat.minFac_dvd _
  have hl : n+3 < p := by
    by_contra! h
    have h2 : p ∣ 3*m^2 := dvd_mul_of_dvd_right
      (dvd_pow (Nat.dvd_factorial hp.pos h) (by decide : 2 ≠ 0)) _
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub h1 h2)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := nonsquare (p := p) (by omega)
  refine ⟨p,hp,by omega,by omega,(3:ZMod p)*m,t,?_,ht⟩
  have e := (ZMod.natCast_eq_zero_iff _ p).mpr h1
  push_cast at e
  linear_combination 3*e

end ZHex

namespace ZHex

theorem cubic_test {F : Type} [Field F] (hn3 : (3:F) ≠ 0) {X : Type}
    (f : X → F) (hinj : Function.Injective f)
    (ha : ∀ x y z, f x + f z = f y + f y → x = y)
    (a a' b b' c c' : X) (h1 : f a+f a'=f b+f b') (h2 : f a+f a'=f c+f c')
    (h3 : f a+f b+f c=f a'+f b'+f c')
    (h4 : f a^3+f b^3+f c^3=f a'^3+f b'^3+f c'^3) : a = a' := by
  have h := cube_balance _ _ _ _ _ _ h1 h2 h3 h4
  simp only [mul_eq_zero,hn3,false_or,sub_eq_zero] at h
  rcases h with (h|h)|h
  · exact hinj h
  · rw [← h] at h1
    exact (ha a b a' h1).trans (ha a' b a (by rw [add_comm]; exact h1)).symm
  · rw [← h] at h2
    exact (ha a c a' h2).trans (ha a' c a (by rw [add_comm]; exact h2)).symm

theorem ap_free_in_field {p : ℕ} [Fact p.Prime] :
    ∃ B : Finset ℕ, B.card = rothNumberNat (p/2) ∧
      ∃ f : ↥B → ZMod p, Function.Injective f ∧ ∀ x y z, f x + f z = f y + f y → x = y := by
  obtain ⟨B,hB,hc,ha⟩ := rothNumberNat_spec (p/2)
  let f : ↥B → ZMod p := fun a => a.val
  have hb : ∀ x : ↥B, x.val < p/2 := fun x => mem_range.mp (hB x.property)
  have lift : ∀ x y z : ↥B, f x + f z = f y + f y → x = y := by
    intro x y z h
    change (x.val : ZMod p) + z.val = (y.val : ZMod p) + y.val at h
    have hh := congrArg ZMod.val h
    have hx := hb x
    have hy := hb y
    have hz := hb z
    rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast,
      Nat.mod_eq_of_lt (show x.val+z.val < p by omega),
      Nat.mod_eq_of_lt (show y.val+y.val < p by omega)] at hh
    exact Subtype.ext (ha x.property y.property z.property hh)
  exact ⟨B,hc,f,fun x y h => lift x y x (by rw [h]),lift⟩

theorem scalar_power {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {s : ZMod p} (hs : s^2 = -3) (k N : ℕ) (hn : ((3*p)^4)^k ≤ N) :
    (rothNumberNat (p/2) * p^2)^k ≤ r N := by
  obtain ⟨B,hB,f,hi,ha⟩ := ap_free_in_field (p := p)
  obtain ⟨t,ht⟩ := nonsquare hp
  let F : ↥B → Unit → ZMod p := fun a _ => f a
  let G : ↥B → Unit → ZMod p := fun a _ => f a ^ 3
  have h : Function.Injective F := fun _ _ e => hi (congrFun e ())
  have e := build_power hp ht hs F G h (fun a a' b b' c c' h1 h2 h3 h4 =>
    cubic_test (odd_zmod hp).2 f hi ha a a' b b' c c' (congrFun h1 ()) (congrFun h2 ())
      (congrFun h3 ()) (congrFun h4 ())) k N (by simpa using hn)
  simpa [hB] using e

end ZHex

namespace ZHex

theorem large_prime (L : ℝ) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 3 < p ∧ L < Real.log p ∧ ∃ s t : ZMod p,
      s^2 = -3 ∧ ∀ z : ZMod p, z^2 ≠ t := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp L)
  obtain ⟨p,hp,hg,hb,h⟩ := available (m+n)
  have he := hm.trans (show (m : ℝ) < p by exact_mod_cast (show m < p by omega))
  have hx := Real.log_lt_log (Real.exp_pos _) he
  rw [Real.log_exp] at hx
  exact ⟨p,hp,by omega,hb,hx,h⟩

theorem room {a t : ℝ} (ha : a < 3/4)
    (ht : (1+16/(3-4*a))^2 < t) :
    4*Real.sqrt t + 8 < (3-4*a)*t := by
  have hd : 0 < 3 - 4*a := by linarith
  have ht' := Real.lt_sqrt_of_sq_lt ht
  have hr : 1 < Real.sqrt t := by
    have h0 : 0 < 16/(3-4*a) := by positivity
    linarith
  have h1 : 16 < Real.sqrt t * (3-4*a) := (div_lt_iff₀ hd).mp (by linarith)
  have h2 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < Real.sqrt t)
  have h3 := Real.sq_sqrt (by nlinarith [sq_nonneg (1+16/(3-4*a))] : 0 ≤ t)
  nlinarith [congrArg (fun u => (3-4*a)*u) h3]

theorem scalar_room {p : ℕ} (hp : 3 < p) {a : ℝ} (ha : a < 3/4)
    (ht : (1+16/(3-4*a))^2 < Real.log p) :
    (((3*p)^4 : ℕ) : ℝ)^a < ((rothNumberNat (p/2)*p^2 : ℕ) : ℝ) := by
  let P := (p : ℝ)
  let M := ((p/2 : ℕ) : ℝ)
  have hP : 0 < P := by unfold P; exact_mod_cast (show 0 < p by omega)
  have hM : 0 < M := by unfold M; exact_mod_cast (show 0 < p/2 by omega)
  have hq : P ≤ 3*M := by unfold P M; exact_mod_cast (show p ≤ 3*(p/2) by omega)
  have hM' : M ≤ P := by unfold P M; exact_mod_cast (show p/2 ≤ p by omega)
  have h2 := Real.log_le_log hP hq
  rw [Real.log_mul (by norm_num) hM.ne'] at h2
  have h3 := Real.sqrt_le_sqrt (Real.log_le_log hM hM')
  have h4 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h5 : 4*a*Real.log 3 ≤ 6 := by
    nlinarith [Real.log_nonneg (by norm_num : (1:ℝ)≤3)]
  have h6 : 4*Real.sqrt (Real.log P)+8 < (3-4*a)*Real.log P := room ha ht
  push_cast
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
    (Behrend.roth_lower_bound (N := p/2)) (sq_nonneg (p:ℝ)))
  change ((3*P)^4)^a < M * Real.exp (-4 * Real.sqrt (Real.log M)) * P^2
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_rpow (by positivity),Real.log_pow,Real.log_mul (by norm_num) hP.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul hM.ne' (by positivity),
    Real.log_exp,Real.log_pow]
  norm_num
  linarith

theorem three_quarters {a : ℝ} (ha : a < 3/4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ)^a ≤ (r N : ℝ) := by
  let b := max a 0
  have hb : b < 3/4 := max_lt ha (by norm_num)
  obtain ⟨p,pp,_,hp,ht,s,_,hs,_⟩ := large_prime ((1+16/(3-4*b))^2) 0
  have : Fact p.Prime := ⟨pp⟩
  exact extend_rate (le_max_left a 0) (exponent_of_powers (le_max_right a 0)
    (one_lt_pow₀ (by omega : 1 < 3*p) (by decide : 4 ≠ 0))
    (scalar_room hp hb ht) (scalar_power hp hs))

end ZHex

namespace ZHex

theorem room_for_quotient {p m : ℕ} [Fact p.Prime]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (hv : Fintype.card V < p^(m+1)) :
    ∃ E : V →ₗ[ZMod p] (Fin m → ZMod p), Function.Injective E := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card] at hv
  have h := (Nat.pow_lt_pow_iff_right (Fact.out (p := p.Prime)).one_lt).mp hv
  let d := m - Module.finrank (ZMod p) V
  have hd : Module.finrank (ZMod p) (V × (Fin d → ZMod p)) =
      Module.finrank (ZMod p) (Fin m → ZMod p) := by
    simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    unfold d
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hd
  exact ⟨e.toLinearMap.comp (LinearMap.inl _ _ _),e.injective.comp LinearMap.inl_injective⟩

theorem avoid_cone {p m : ℕ} [Fact p.Prime]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (D : Finset V) (hz : 0 ∈ D) (hD : ∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D)
    (hc : D.card < p^(m+1)) :
    ∃ L : V →ₗ[ZMod p] (Fin m → ZMod p), ∀ x ∈ D, L x = 0 → x = 0 := by
  classical
  let S : Set (Submodule (ZMod p) V) := {W | ∀ x ∈ D, x ∈ W → x = 0}
  obtain ⟨W,hW,hmax⟩ := (Set.toFinite S).exists_maximal
    ⟨⊥,fun x _ hx => (Submodule.mem_bot _).mp hx⟩
  change ∀ x ∈ D, x ∈ W → x = 0 at hW
  have surj : Function.Surjective (fun x : ↥D => W.mkQ x.val) := by
    intro y
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    by_cases hx : x ∈ W
    · exact ⟨⟨0,hz⟩,(map_zero W.mkQ).trans ((Submodule.Quotient.mk_eq_zero W).mpr hx).symm⟩
    have hn : ¬ W ⊔ Submodule.span (ZMod p) {x} ∈ S := by
      intro he
      have h := hmax he le_sup_left
      exact hx (h (Submodule.mem_sup_right (Submodule.subset_span (by simp))))
    change ¬ ∀ z ∈ D, z ∈ W ⊔ Submodule.span (ZMod p) {x} → z = 0 at hn
    push Not at hn
    obtain ⟨z,hzD,hzW,hzne⟩ := hn
    obtain ⟨u,hu,v,hv,hev⟩ := Submodule.mem_sup.mp hzW
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hcn : c ≠ 0 := by
      intro h
      rw [h,zero_smul,add_zero] at hev
      exact hzne (hW z hzD (hev ▸ hu))
    refine ⟨⟨c⁻¹ • z,hD _ hzD _⟩,?_⟩
    change W.mkQ (c⁻¹ • z) = W.mkQ x
    rw [← hev,smul_add,inv_smul_smul₀ hcn,map_add]
    have he : W.mkQ (c⁻¹ • u) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (W.smul_mem _ hu)
    rw [he,zero_add]
  let : Fintype (V ⧸ W) := Fintype.ofSurjective _ surj
  have hq := Fintype.card_le_of_surjective _ surj
  rw [Fintype.card_coe] at hq
  obtain ⟨E,hi⟩ := room_for_quotient (hq.trans_lt hc)
  refine ⟨E.comp W.mkQ,fun x hx he => hW x hx ?_⟩
  exact (Submodule.Quotient.mk_eq_zero W).mp (hi (he.trans (map_zero E).symm))


theorem full_cone {p m : ℕ} [Fact p.Prime]
    (L : (Fin (m+1) → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)) :
    ∃ x, x ≠ 0 ∧ L x = 0 := by
  by_contra! h
  have hinj : Function.Injective L := by
    intro a b e
    by_contra n
    exact h (a-b) (sub_ne_zero.mpr n) (by rw [map_sub,e,sub_self])
  have c := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin] at c
  exact Nat.not_succ_le_self m ((Nat.pow_le_pow_iff_right (Fact.out (p := p.Prime)).one_lt).mp c)

theorem signed_cube {F : Type} [Field F] (x x' y y' z z' : F) (h1 : x+x' = y+y') (h2 : x+x' = z+z')
    (h3 : x+y+z = x'+y'+z') :
    4 * (x^3+y^3+z^3 - (x'^3+y'^3+z'^3)) = 3 * (x-x') * (y-y') * (z-z') := by
  have a : (x-x') + (y-y') = -(z-z') := by linear_combination h3
  linear_combination 3*(x+x')^2*h3 - 3*(y-y')*((x+x')+(y+y'))*h1 -
    3*(z-z')*((x+x')+(z+z'))*h2 +
    ((x-x')^2 + (y-y')^2 + (z-z')^2 -
    (x-x')*(y-y') - (x-x')*(z-z') - (y-y')*(z-z'))*a

end ZHex

namespace ZHex

theorem compress {d k m p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (B D : Finset (Fin d → ZMod p)) (g : (Fin d → ZMod p) → Fin k → ZMod p)
    (ha : ∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i)
    (hz : 0 ∈ D) (hD : ∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) (hc : D.card < p^(m+1))
    (hr : ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      g a+g b+g c=g a'+g b'+g c' → (a-a')*(b-b')*(c-c') ∈ D) :
    ∃ G : ↥B → Fin k ⊕ Fin m → ZMod p, ∀ a a' b b' c c' : ↥B,
      a.val + a'.val = b.val + b'.val → a.val + a'.val = c.val + c'.val →
      a.val + b.val + c.val = a'.val + b'.val + c'.val →
      G a + G b + G c = G a' + G b' + G c' → a = a' := by
  obtain ⟨L,hL⟩ := avoid_cone D hz hD hc
  let G : ↥B → Fin k ⊕ Fin m → ZMod p := fun x => Sum.elim (g x.val) (L (x.val^3))
  refine ⟨G,?_⟩
  intro a a' b b' c c' h1 h2 h3 h4
  have h5 : g a.val+g b.val+g c.val=g a'.val+g b'.val+g c'.val :=
    funext (fun i => congrFun h4 (.inl i))
  have h6 : L (a.val^3)+L (b.val^3)+L (c.val^3)=L (a'.val^3)+L (b'.val^3)+L (c'.val^3) :=
    funext (fun i => congrFun h4 (.inr i))
  let v := (a.val-a'.val)*(b.val-b'.val)*(c.val-c'.val)
  have hv : v ∈ D := hr _ a.property _ a'.property _ b.property _ b'.property _
    c.property _ c'.property h1 h2 h3 h5
  have e : (4:ZMod p) • (a.val^3+b.val^3+c.val^3-(a'.val^3+b'.val^3+c'.val^3)) =
      (3:ZMod p) • v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,v,Pi.mul_apply]
    rw [← mul_assoc,← mul_assoc]
    exact signed_cube _ _ _ _ _ _ (congrFun h1 i) (congrFun h2 i) (congrFun h3 i)
  have e1 := congrArg L e
  rw [map_smul,map_sub,map_add,map_add,map_add,map_add,h6,sub_self,smul_zero,map_smul] at e1
  have hv0 := hL _ hv ((smul_eq_zero.mp e1.symm).resolve_left (odd_zmod hp).2)
  apply Subtype.ext
  funext i
  have hi := congrFun hv0 i
  have h1i := congrFun h1 i
  have h2i := congrFun h2 i
  simp only [v,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply,mul_eq_zero,sub_eq_zero] at hi
  simp only [Pi.add_apply] at h1i h2i
  rcases hi with (hi|hi)|hi
  · exact hi
  · rw [← hi] at h1i
    exact (ha i _ a.property _ b.property _ a'.property h1i).trans
      (ha i _ a'.property _ b.property _ a.property (by rw [add_comm]; exact h1i)).symm
  · rw [← hi] at h2i
    exact (ha i _ a.property _ c.property _ a'.property h2i).trans
      (ha i _ a'.property _ c.property _ a.property (by rw [add_comm]; exact h2i)).symm


theorem cone_power {d k m p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (B D : Finset (Fin d → ZMod p)) (g : (Fin d → ZMod p) → Fin k → ZMod p)
    (ha : ∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i)
    (hz : 0 ∈ D) (hD : ∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) (hc : D.card < p^(m+1))
    (hr : ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      g a+g b+g c=g a'+g b'+g c' → (a-a')*(b-b')*(c-c') ∈ D)
    {s : ZMod p} (hs : s^2 = -3)
    (l N : ℕ) (hN : ((3*p)^(d+3*(k+m)))^l ≤ N) :
    (B.card*p^(2*(k+m)))^l ≤ r N := by
  obtain ⟨t,ht⟩ := nonsquare hp
  obtain ⟨G,hG⟩ := compress hp B D g ha hz hD hc hr
  have h := build_power hp ht hs (fun a : ↥B => a.val) G Subtype.val_injective hG l N
    (by simpa using hN)
  simpa using h

theorem cone_rate {d k m p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (B D : Finset (Fin d → ZMod p)) (g : (Fin d → ZMod p) → Fin k → ZMod p)
    (ha : ∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i)
    (hz : 0 ∈ D) (hD : ∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) (hc : D.card < p^(m+1))
    (hr : ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      g a+g b+g c=g a'+g b'+g c' → (a-a')*(b-b')*(c-c') ∈ D)
    {s : ZMod p} (hs : s^2 = -3) {a : ℝ} (ha' : 0 ≤ a)
    (hd : 0 < d+3*(k+m))
    (hsize : (((3*p)^(d+3*(k+m)) : ℕ) : ℝ)^a < ((B.card*p^(2*(k+m)) : ℕ) : ℝ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ)^a ≤ (r N : ℝ) :=
  exponent_of_powers ha' (one_lt_pow₀ (by omega : 1 < 3*p) hd.ne') hsize
    (cone_power hp B D g ha hz hD hc hr hs)

end ZHex

namespace ZHex

theorem intersection {V : Type} [Fintype V] [AddCommGroup V] (B C : Finset V)
    {n : ℕ} (h : Fintype.card V * n ≤ B.card * C.card) :
    ∃ t : V, ∃ F : Finset V, n ≤ F.card ∧ F ⊆ B ∧ ∀ x ∈ F, x+t ∈ C := by
  classical
  let f : V × V → V := fun x => x.2-x.1
  obtain ⟨t,_,ht⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := B ×ˢ C) (t := univ) (n := n) (f := f) (fun _ _ => mem_univ _) univ_nonempty
    (by rwa [card_univ,card_product])
  let S := (B ×ˢ C).filter (fun x => f x = t)
  have hs : ∀ x ∈ S, x.1 ∈ B ∧ x.2 ∈ C ∧ x.1+t=x.2 := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp h1
    exact ⟨ha,hb,by rw [← h2]; unfold f; abel⟩
  refine ⟨t,S.image Prod.fst,?_,?_,?_⟩
  · have hi : Set.InjOn Prod.fst (S : Set (V × V)) := by
      intro x hx y hy e
      exact Prod.ext e (by rw [← (hs x hx).2.2,← (hs y hy).2.2,e])
    rwa [card_image_iff.mpr hi]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hs y hy).1
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [(hs y hy).2.2]
    exact (hs y hy).2.1

theorem first_check {d p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {a a' b b' c c' : Fin d → ZMod p}
    (h1 : a+a'=b+b') (h2 : a+a'=c+c') (h3 : a+b+c=a'+b'+c')
    (h4 : (∑ i, a i^3)+(∑ i, b i^3)+(∑ i, c i^3) =
      (∑ i, a' i^3)+(∑ i, b' i^3)+(∑ i, c' i^3)) :
    (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 := by
  have e : 4 * ((∑ i, a i^3)+(∑ i, b i^3)+(∑ i, c i^3) -
      ((∑ i, a' i^3)+(∑ i, b' i^3)+(∑ i, c' i^3))) =
      3 * (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) := by
    simp only [← sum_add_distrib,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc,← mul_assoc]
    exact signed_cube _ _ _ _ _ _ (congrFun h1 i) (congrFun h2 i) (congrFun h3 i)
  rw [h4,sub_self,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (odd_zmod hp).2

theorem translate_pairs {V : Type} [AddCommGroup V] {a a' b b' : V} (t : V)
    (h : a+a'=b+b') : (a+t)+(a'+t)=(b+t)+(b'+t) := by
  rw [add_add_add_comm,h,add_add_add_comm]

theorem translate_triples {V : Type} [AddCommGroup V] {a a' b b' c c' : V} (t : V)
    (h : a+b+c=a'+b'+c') : (a+t)+(b+t)+(c+t)=(a'+t)+(b'+t)+(c'+t) := by
  calc
    _ = a+b+c+(t+t+t) := by abel
    _ = _ := by rw [h]; abel


theorem joint_powers {d p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hd : 2 ≤ d) (T : (Fin d → ZMod p) → (Fin d → ZMod p) → (Fin d → ZMod p) → Prop)
    (hI : ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      T (a-a') (b-b') (c-c') → (a-a')*(b-b')*(c-c') ∈ D)
    (hII : ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      (¬ T (a-a') (b-b') (c-c')) → (a-a')*(b-b')*(c-c') ∈ D)
    {s : ZMod p} (hs : s^2 = -3) (l N : ℕ) (hN : ((3*p)^(d+9))^l ≤ N) :
    (p^(d+4))^l ≤ r N := by
  obtain ⟨B,D,hB,_,ha,hz,hD,hc,hi⟩ := hI
  obtain ⟨C,E,hC,_,_,hzero,hE,hc',hii⟩ := hII
  have hi0 : Fintype.card (Fin d → ZMod p) * p^(d-2) ≤ B.card * C.card := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    apply le_trans _ (Nat.mul_le_mul hB hC)
    rw [← pow_add,← pow_add,show d+(d-2)=d-1+(d-1) by omega]
  obtain ⟨t,F,hf,sub,sub'⟩ := intersection B C hi0
  let g : (Fin d → ZMod p) → Fin 1 → ZMod p := fun a _ => ∑ i, a i ^ 3
  have hm : p^(d+4) ≤ F.card*p^(2*(1+2)) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hf)
    rw [← pow_add,show d-2+2*(1+2)=d+4 by omega]
  apply le_trans (Nat.pow_le_pow_left hm l)
  refine cone_power hp F (D ∪ E) g
    (fun i x hx y hy z hz' => ha i x (sub hx) y (sub hy) z (sub hz'))
    (mem_union_left _ hz) ?_ ?_ ?_ hs l N hN
  · intro x hx u
    exact mem_union.mpr ((mem_union.mp hx).imp (fun h => hD x h u) (fun h => hE x h u))
  · apply lt_of_le_of_lt ((card_union_le D E).trans (Nat.add_le_add hc hc'))
    have hh := Nat.mul_lt_mul_of_pos_left (show 2 < p by omega) (show 0 < p^2 by positivity)
    rwa [pow_succ,← mul_two]
  · intro a hA a' hA' b hB b' hB' c hC c' hC' h1 h2 h3 h4
    have hr := first_check hp h1 h2 h3 (congrFun h4 0)
    by_cases h : T (a-a') (b-b') (c-c')
    · exact mem_union_left _ (hi a (sub hA) a' (sub hA') b (sub hB) b' (sub hB')
        c (sub hC) c' (sub hC') h1 h2 h3 hr h)
    · apply mem_union_right
      have e := hii _ (sub' _ hA) _ (sub' _ hA') _ (sub' _ hB) _ (sub' _ hB')
        _ (sub' _ hC) _ (sub' _ hC') (translate_pairs t h1) (translate_pairs t h2)
        (translate_triples t h3)
      simp only [Pi.add_apply,add_sub_add_right_eq_sub] at e
      exact e hr h

end ZHex

namespace ZHex

theorem fit {a : ℝ} (ha : a < 1) :
    ∃ d : ℕ, 2 ≤ d ∧ (↑d+9 : ℝ)*a < ↑d+3 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (6/(1-a))
  have h := (div_lt_iff₀ (by linarith : 0 < 1-a)).mp hn
  exact ⟨n+2,by omega,by push_cast; nlinarith⟩

theorem fit_rate {a : ℝ} {p d : ℕ} (hp : 3 < p) (hp' : 3^(d+3) < p)
    (hd : (↑d+9 : ℝ)*a < ↑d+3) :
    (((3*p)^(d+9) : ℕ) : ℝ)^a < ((p^(d+4) : ℕ) : ℝ) := by
  have h : (1:ℝ) < 3 * p := by exact_mod_cast (show 1 < 3*p by omega)
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,← Real.rpow_natCast_mul (by positivity)]
  apply lt_trans (b := (3*(p:ℝ))^((↑(d+3 : ℕ) : ℝ)))
  · exact Real.rpow_lt_rpow_of_exponent_lt h (by push_cast; exact hd)
  rw [Real.rpow_natCast,mul_pow,Nat.cast_pow,show d+4=d+3+1 by omega,pow_succ' _ (d+3)]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hp') (by positivity)

theorem forward (hI : ∀ d : ℕ, 2 ≤ d → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let T := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) = v (y i) ∧ v (y i) = v (z i)
    ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      T (a-a') (b-b') (c-c') → (a-a')*(b-b')*(c-c') ∈ D)
    (hII : ∀ d : ℕ, 2 ≤ d → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let T := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) = v (y i) ∧ v (y i) = v (z i)
    ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      (¬ T (a-a') (b-b') (c-c')) → (a-a')*(b-b')*(c-c') ∈ D) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (1-ε) ≤ (r N : ℝ) := by
  intro ε hε
  let a := max (1-ε) 0
  have ha : a < 1 := max_lt (by linarith) (by norm_num)
  obtain ⟨d,hd,hda⟩ := fit ha
  obtain ⟨n,hn⟩ := hI d hd
  obtain ⟨l,hl⟩ := hII d hd
  obtain ⟨p,pp,hp',hp,s,_,hs,_⟩ := available (n+l+3^(d+3))
  have : Fact p.Prime := ⟨pp⟩
  let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
  let T := fun x y z : Fin d → ZMod p =>
    ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) = v (y i) ∧ v (y i) = v (z i)
  have hn0 : n+l < p := lt_of_le_of_lt (Nat.le_add_right _ _) hp'
  have pow := joint_powers hp hd T (hn p pp (by omega)) (hl p pp (by omega)) hs
  exact extend_rate (le_max_left (1-ε) 0)
    (exponent_of_powers (le_max_right (1-ε) 0)
      (one_lt_pow₀ (by omega : 1 < 3*p) (show d+9 ≠ 0 by omega))
      (fit_rate hp (by omega) hda) pow)

end ZHex

namespace ZHex

theorem collapse {A : Finset ℤ} (h : ¬ ContainsSixPoints A)
    (hb : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x+(t:ℤ)*z=y+t*y → x=y) :
    ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ A, ∀ b' ∈ A, ∀ c ∈ A, ∀ c' ∈ A,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' → a=a' := by
  intro a ha a' ha' b hb0 b' hb' c hc c' hc' h1 h2 h3
  by_contra hn
  let k := (a+a')/2
  let u := a-k
  let v := b-k
  have e1 : k+u=a := by unfold u; omega
  have e2 : k-u=a' := by unfold u k; omega
  have e3 : k+v=b := by unfold v; omega
  have e4 : k-v=b' := by unfold v k; omega
  have e5 : k+(u+v)=c' := by unfold u v k; omega
  have e6 : k-(u+v)=c := by unfold u v k; omega
  have ap := hb 1 (by decide) (by decide)
  have rat := hb 2 (by decide) (by decide)
  have hv : v ≠ 0 := by
    intro eq
    have := ap _ ha _ hb0 _ ha' (by omega)
    omega
  have hw : u+v ≠ 0 := by
    intro eq
    have := ap _ ha _ hc _ ha' (by omega)
    omega
  have hbb : u ≠ v := by
    intro eq
    have := rat _ ha _ ha' _ hc (by omega)
    omega
  have hac : u ≠ -(u+v) := by
    intro eq
    have := rat _ ha _ ha' _ hb0 (by omega)
    omega
  have hbc : v ≠ -(u+v) := by
    intro eq
    have := rat _ hb0 _ hb' _ ha (by omega)
    omega
  apply h
  refine ⟨k,u,v,?_,?_⟩
  · simp [sixPoints]
    have hu : u ≠ 0 := by omega
    clear * - hu hv hw hbb hac hbc k u v
    omega
  · simp only [sixPoints,e1,e2,e3,e4,e5,e6,List.mem_cons,List.not_mem_nil,or_false]
    intro x hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem attain (n : ℕ) : ∃ A : Finset ℤ, A ⊆ Icc 1 (n : ℤ) ∧
    ¬ ContainsSixPoints A ∧ A.card = r n := by
  exact Nat.sSup_mem (s := {k : ℕ | ∃ A : Finset ℤ, A ⊆ Icc 1 (n : ℤ) ∧
    ¬ ContainsSixPoints A ∧ A.card = k})
    ⟨0,∅,empty_subset _,fun hh => by
      obtain ⟨_,hx,_⟩ := six_to_balance hh
      exact notMem_empty _ hx,rfl⟩
    ⟨n,by rintro k ⟨B,h,_,rfl⟩; simpa using card_le_card h⟩

end ZHex

namespace ZHex

theorem weighted_rows {n m k : ℕ} {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n m k) (hy : y ∈ Behrend.sphere n m k)
    (hz : z ∈ Behrend.sphere n m k) (t : ℕ)
    (h : x+t • z = y+t • y) : x=y := by
  have hn : ∀ w ∈ Behrend.sphere n m k, ∑ i, (w i : ℤ)^2 = k := by
    intro w hw
    have he : ∑ i, w i ^ 2 = k := (mem_filter.mp hw).2
    exact_mod_cast he
  have hp : ∀ i, ((x i:ℤ)-y i)^2+(t:ℤ)*((z i:ℤ)-y i)^2 =
      (x i:ℤ)^2+t*(z i:ℤ)^2-((y i:ℤ)^2+t*(y i:ℤ)^2) := by
    intro i
    have e := congrArg (fun a : ℕ => (a:ℤ)) (congrFun h i)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_mul] at e
    linear_combination -2*(y i:ℤ)*e
  have e : (∑ i, (((x i:ℤ)-y i)^2+(t:ℤ)*((z i:ℤ)-y i)^2)) = 0 := by
    simp_rw [hp]
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      hn _ hx,hn _ hy,hn _ hz,sub_self]
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp e i (mem_univ _)
  have hq := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).mp hi
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hq.1)
  exact_mod_cast he

theorem stretch {n m k : ℕ} {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n m k) (hy : y ∈ Behrend.sphere n m k)
    (hz : z ∈ Behrend.sphere n m k) {t : ℕ} (ht : t ≤ 2)
    (h : Behrend.map (3*m) x + t * Behrend.map (3*m) z =
      Behrend.map (3*m) y + t * Behrend.map (3*m) y) : x=y := by
  have hb : ∀ a ∈ Behrend.sphere n m k, ∀ b ∈ Behrend.sphere n m k,
      ∀ i, (a+t • b) i < 3*m := by
    intro a ha b hb i
    have u := Behrend.mem_box.mp (Behrend.sphere_subset_box ha) i
    have v := Behrend.mem_box.mp (Behrend.sphere_subset_box hb) i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have := Nat.mul_le_mul_right (b i) ht
    omega
  apply weighted_rows hx hy hz t
  apply Behrend.map_injOn (d := 3*m) (hb _ hx _ hz) (hb _ hy _ hy)
  rw [map_add,map_nsmul,map_add,map_nsmul,smul_eq_mul,smul_eq_mul]
  exact h


theorem sieve (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∃ A : Finset ℤ, (∀ x ∈ A, 0 ≤ x ∧ x < (↑((3*m)^n : ℕ) : ℤ)) ∧
      m^n ≤ A.card * (n*m^2) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ 2 → ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x+(t:ℤ)*z=y+t*y → x=y := by
  obtain ⟨k,hk⟩ := Behrend.exists_large_sphere n m
  let S := Behrend.sphere n m k
  let f : (Fin n → ℕ) → ℤ := fun x => Behrend.map (3*m) x
  have hb : ∀ x ∈ S, ∀ i, x i < 3*m := by
    intro x hx i
    have h := Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
    omega
  have hi : Set.InjOn f (S : Set (Fin n → ℕ)) := by
    intro x hx y hy e
    exact Behrend.map_injOn (hb x hx) (hb y hy)
      (show Behrend.map (3*m) x = Behrend.map (3*m) y from Int.ofNat_inj.mp e)
  refine ⟨S.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    unfold f
    exact ⟨by positivity,by exact_mod_cast pack_bound (d := 3*m) (hb v hv)⟩
  · rw [card_image_iff.mpr hi]
    have hh := (div_le_iff₀ (by positivity)).mp hk
    exact_mod_cast hh
  · intro t _ ht a ha b hb c hc e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    apply congrArg f
    apply stretch hx hy hz ht
    unfold f at e
    exact_mod_cast e

end ZHex

namespace ZHex

theorem difference_count {n m s r : ℕ} (hn : 4 ≤ n) (hm : 6*n ≤ m)
    (hs : m^n ≤ s * (n*m^2)) (hr : (3*m)^(n-1) ≤ r) :
    2*(3*m)^n * m^(n-4) ≤ r*s := by
  have h1 : 0 < m := by omega
  have h2 : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n*m^2 by positivity)
  rw [mul_assoc r]
  apply le_trans _ (Nat.mul_le_mul hr hs)
  have h3 : (3*m)^n = (3*m)^(n-1)*(3*m) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [h3]
  calc
    _ = (3*m)^(n-1)*(6*n*m^3*m^(n-4)) := by ring
    _ ≤ (3*m)^(n-1)*(m*m^3*m^(n-4)) := by gcongr
    _ = (3*m)^(n-1)*m^n := by
      rw [← pow_succ',← pow_add,show 3+1+(n-4)=n by omega]

theorem thinning {n m : ℕ} (hn : 4 ≤ n) (hm : 6*n ≤ m)
    (hr : (3*m)^(n-1) ≤ r ((3*m)^n)) :
    ∃ A : Finset ℤ, A ⊆ Icc 1 (↑((3*m)^n : ℕ) : ℤ) ∧ m^(n-4) ≤ A.card ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ 2 → ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x+(t:ℤ)*z=y+t*y → x=y) ∧
      (∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ A, ∀ b' ∈ A, ∀ c ∈ A, ∀ c' ∈ A,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' → a=a') := by
  obtain ⟨B,hB,hf,hb⟩ := attain ((3*m)^n)
  obtain ⟨S,hS,hs,hc⟩ := sieve n m (by omega) (by omega)
  have hsize := difference_count hn hm hs (hr.trans_eq hb.symm)
  let Q := (↑((3*m)^n : ℕ) : ℤ)
  let f : ℤ × ℤ → ℤ := fun z => z.2-z.1
  have hmem : ∀ z ∈ B ×ˢ S, f z ∈ Icc (-Q) (Q-1) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hB hx)
    obtain ⟨h3,h4⟩ := hS z.2 hy
    rw [mem_Icc]
    unfold f Q
    omega
  have ht : (Icc (-Q) (Q-1)).card = 2*(3*m)^n := by
    rw [Int.card_Icc]
    unfold Q
    omega
  obtain ⟨v,_,hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (n := m^(n-4)) hmem (by rw [← card_pos,ht]; have : 0 < m := (by omega); positivity)
    (by rwa [ht,card_product])
  let R := (B ×ˢ S).filter (fun x => f x = v)
  have hi : ∀ x ∈ R, x.1 ∈ B ∧ x.2 ∈ S ∧ x.1+v=x.2 := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_filter.mp hx
    obtain ⟨hu,hw⟩ := mem_product.mp hp
    exact ⟨hu,hw,by unfold f at hq; omega⟩
  let A := R.image Prod.fst
  have hi' : ∀ x ∈ A, x ∈ B ∧ x+v ∈ S := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨(hi z hz).1,(hi z hz).2.2.symm ▸ (hi z hz).2.1⟩
  have hb' : A ⊆ B := fun x hx => (hi' _ hx).1
  have ht' : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x+(t:ℤ)*z=y+t*y → x=y := by
    intro t ht ht' x hx y hy z hz he
    have e := hc t ht ht' _ (hi' _ hx).2 _ (hi' _ hy).2 _ (hi' _ hz).2
      (by linear_combination he)
    exact add_right_cancel e
  refine ⟨A,hb'.trans hB,?_,ht',collapse (fun h => ?_) ht'⟩
  · have inj : Set.InjOn Prod.fst (R : Set (ℤ × ℤ)) := by
      intro x hx y hy e
      exact Prod.ext e (by rw [← (hi x hx).2.2,← (hi y hy).2.2,e])
    unfold A
    rwa [card_image_iff.mpr inj]
  · obtain ⟨k,u,v,h1,h2⟩ := h
    exact hf ⟨k,u,v,h1,fun a ha => hb' (h2 a ha)⟩

end ZHex

namespace ZHex

theorem pick_scale {p n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hp : (15*M)^n ≤ p) :
    ∃ m : ℕ, M ≤ m ∧ 4*(3*m)^n < p ∧ p < (30*m)^n := by
  let q := Nat.nthRoot n p
  let m := q/15
  have hq : 15*M ≤ q := (Nat.le_nthRoot_iff (by omega : n ≠ 0)).mpr hp
  have hm : M ≤ m := by unfold m; omega
  refine ⟨m,hm,?_,?_⟩
  · have h1 : 4 < 5^n := lt_of_lt_of_le (show 4 < 5^1 by decide) (Nat.pow_le_pow_right (by decide) hn)
    calc
      _ < 5^n * (3*m)^n := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) _)
      _ = (15*m)^n := by rw [← mul_pow]; ring_nf
      _ ≤ q^n := Nat.pow_le_pow_left (by unfold m; omega) _
      _ ≤ p := Nat.pow_nthRoot_le_iff.mpr (.inl (by omega))
  · exact lt_of_lt_of_le (Nat.lt_pow_nthRoot_add_one (by omega : n ≠ 0) p)
      (Nat.pow_le_pow_left (show q+1 ≤ 30*m by unfold m; omega) _)

theorem integer_rate {q n : ℕ} (hq : 0 < q) (hn : 1 ≤ n)
    (h : (((q^n : ℕ) : ℝ) ^ (1-(1:ℝ)/n)) ≤ (r (q^n) : ℝ)) :
    q^(n-1) ≤ r (q^n) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    show (n:ℝ) * (1-1/n) = ↑(n-1 : ℕ) by
      rw [Nat.cast_sub hn,Nat.cast_one]
      field_simp,
    Real.rpow_natCast] at h
  exact_mod_cast h

theorem strong_interval (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (1-ε) ≤ (r N : ℝ))
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ∃ A : Finset ℤ,
      (∀ x ∈ A, 1 ≤ x ∧ 4*x < (p : ℤ)) ∧ p^(d-1) ≤ A.card^d ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ 2 → ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x+(t:ℤ)*z=y+t*y → x=y) ∧ (∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ A, ∀ b' ∈ A, ∀ c ∈ A, ∀ c' ∈ A,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' → a=a') := by
  let n := 8*d
  have hn : 4 ≤ n := by unfold n; omega
  obtain ⟨N,hN⟩ := h (1/(n:ℝ)) (by positivity)
  let M := N + 6*n + 30^n
  have hM : N + 6*n ≤ M := Nat.le_add_right _ _
  have hM' : 30^n ≤ M := Nat.le_add_left _ _
  refine ⟨(15*M)^n,?_⟩
  intro p hp
  obtain ⟨m,hm,hl,hu⟩ := pick_scale (by omega : 1 ≤ n) (by omega : 1 ≤ M) hp
  have hmp : 0 < m := by omega
  have hN' : N ≤ (3*m)^n := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < 3*m by omega) (show 1 ≤ n by omega))
    rw [pow_one]
    omega
  obtain ⟨A,hA,hc,ha,hf⟩ := thinning hn (show 6*n ≤ m by omega)
    (integer_rate (by omega) (by omega) (hN _ hN'))
  refine ⟨A,fun x hx => ?_,?_,ha,hf⟩
  · have := mem_Icc.mp (hA hx)
    omega
  · have hu' : p ≤ m^(n+1) := by
      rw [mul_pow] at hu
      rw [pow_succ']
      exact hu.le.trans (Nat.mul_le_mul_right _ (hM'.trans hm))
    refine le_trans (Nat.pow_le_pow_left hu' (d-1))
      (le_trans ?_ (Nat.pow_le_pow_left hc d))
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right hmp
    zify [show 1 ≤ d by omega, show 4 ≤ n by omega]
    unfold n
    push_cast
    nlinarith

end ZHex

namespace ZHex

theorem small_val {p : ℕ} {x : ℤ} (hx : 0 ≤ x) (hy : x < (p:ℤ)) :
    ((x : ZMod p).val : ℤ) = x := by
  have h : x.toNat < p := by omega
  have h1 : (x:ZMod p) = ↑x.toNat := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hx]
  rw [h1,ZMod.val_natCast_of_lt h,Int.toNat_of_nonneg hx]

theorem small_eq {p : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hx' : x < (p:ℤ))
    (hy : 0 ≤ y) (hy' : y < (p:ℤ)) (e : (x : ZMod p) = y) : x = y :=
  (small_val hx hx').symm.trans ((congrArg (fun w : ZMod p => (w.val:ℤ)) e).trans (small_val hy hy'))

theorem power_box {d p : ℕ} [Fact p.Prime] (A : Finset ℤ)
    (hb : (∀ x ∈ A, 1 ≤ x ∧ 4*x < (p : ℤ))) (hc : p^(d-1) ≤ A.card^d)
    (ha : ∀ t : ℕ, 1 ≤ t → t ≤ 2 → ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x+(t:ℤ)*z=y+t*y → x=y)
    (hf : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ A, ∀ b' ∈ A, ∀ c ∈ A, ∀ c' ∈ A,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' → a=a') :
    ∃ B : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧ (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧ (∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' → a = a') := by
  let C := A.image (fun x : ℤ => (x : ZMod p))
  let B := Fintype.piFinset (fun _ : Fin d => C)
  have hi : Set.InjOn (fun x : ℤ => (x : ZMod p)) (A : Set ℤ) := by
    intro x hx y hy e
    have u := hb x hx
    have v := hb y hy
    exact small_eq (by omega) (by omega) (by omega) (by omega) e
  have he : C.card = A.card := card_image_of_injOn hi
  have hv : ∀ x ∈ B, ∀ i, ((x i).val : ℤ) ∈ A := by
    intro x hx i
    obtain ⟨z,hz,heq⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
    have h0 := hb z hz
    change (z:ZMod p) = x i at heq
    rw [← heq,small_val (by omega) (by omega)]
    exact hz
  have cast : ∀ x : ZMod p, (((x.val : ℤ) : ZMod p)) = x := by
    intro x
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have pair : ∀ {x y z w : ℤ}, x ∈ A → y ∈ A → z ∈ A → w ∈ A →
      (x:ZMod p)+y=z+w → x+y=z+w := by
    intro x y z w hx hy hz hw e
    have := hb x hx
    have := hb y hy
    have := hb z hz
    have := hb w hw
    apply small_eq (p := p) (by omega) (by omega) (by omega) (by omega)
    simpa only [Int.cast_add] using e
  have triple : ∀ {x y z u v w : ℤ}, x ∈ A → y ∈ A → z ∈ A → u ∈ A → v ∈ A → w ∈ A →
      (x:ZMod p)+y+z=u+v+w → x+y+z=u+v+w := by
    intro x y z u v w hx hy hz hu hv' hw e
    have := hb x hx
    have := hb y hy
    have := hb z hz
    have := hb u hu
    have := hb v hv'
    have := hb w hw
    apply small_eq (p := p) (by omega) (by omega) (by omega) (by omega)
    simpa only [Int.cast_add] using e
  refine ⟨B,?_,?_,?_,?_⟩
  · simpa only [B,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,he] using hc
  · intro x hx i
    have := hb _ (hv _ hx i)
    omega
  · intro i x hx y hy z hz e
    have h0 := pair (hv _ hx i) (hv _ hz i) (hv _ hy i) (hv _ hy i) (by simpa only [cast] using e)
    have h1 := ha 1 (by decide) (by decide) _ (hv _ hx i) _ (hv _ hy i) _ (hv _ hz i)
      (by simpa using h0)
    exact ZMod.val_injective p (by omega)
  · intro a ha a' ha' b hb b' hb' c hc c' hc' h1 h2 h3
    funext i
    have hu := hf _ (hv _ ha i) _ (hv _ ha' i) _ (hv _ hb i) _ (hv _ hb' i)
      _ (hv _ hc i) _ (hv _ hc' i)
      (pair (hv _ ha i) (hv _ ha' i) (hv _ hb i) (hv _ hb' i)
        (by simpa only [cast,Pi.add_apply] using congrFun h1 i))
      (pair (hv _ ha i) (hv _ ha' i) (hv _ hc i) (hv _ hc' i)
        (by simpa only [cast,Pi.add_apply] using congrFun h2 i))
      (triple (hv _ ha i) (hv _ hb i) (hv _ hc i) (hv _ ha' i) (hv _ hb' i) (hv _ hc' i)
        (by simpa only [cast,Pi.add_apply] using congrFun h3 i))
    exact ZMod.val_injective p (by omega)


theorem high_rate_boxes (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (1-ε) ≤ (r N : ℝ))
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → ∃ B : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧ (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧ (∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' → a = a') := by
  obtain ⟨P,hP⟩ := strong_interval h d hd
  refine ⟨P,fun p hp hge => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,hb,hc,ha,hf⟩ := hP p hge
  exact power_box A hb hc ha hf

theorem reverse_test (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (1-ε) ≤ (r N : ℝ))
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p → ∀ T : (Fin d → ZMod p) → (Fin d → ZMod p) → (Fin d → ZMod p) → Prop,
      ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      T (a-a') (b-b') (c-c') → (a-a')*(b-b')*(c-c') ∈ D := by
  obtain ⟨P,hP⟩ := high_rate_boxes h hd
  refine ⟨P,fun p hp hge T => ?_⟩
  obtain ⟨B,hc,hb,ha,hf⟩ := hP p hp hge
  refine ⟨B,{0},hc,hb,ha,mem_singleton_self _,?_,?_,?_⟩
  · intro x hx t
    rw [mem_singleton.mp hx,smul_zero]
    exact mem_singleton_self _
  · rw [card_singleton]
    exact Nat.one_le_pow _ _ hp.pos
  · intro a ha a' ha' b hb b' hb' c hc c' hc' h1 h2 h3 _ _
    rw [hf _ ha _ ha' _ hb _ hb' _ hc _ hc' h1 h2 h3,sub_self,zero_mul,zero_mul]
    exact mem_singleton_self _

end ZHex

namespace ZHex

theorem cross_root {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hc : Fintype.card F = p^2) :
    (2:F) ≠ 0 ∧ (3:F) ≠ 0 ∧ ∃ s t : F, s^2 = -3 ∧ ∀ z : F, z^2 ≠ t := by
  let f := algebraMap (ZMod p) F
  have hf := f.injective
  have h2 : (2:F) ≠ 0 := by simpa only [map_ofNat,map_zero] using hf.ne (odd_zmod hp).1
  have h3 : (3:F) ≠ 0 := by simpa only [map_ofNat,map_zero] using hf.ne (odd_zmod hp).2
  have r : ringChar F = p := CharP.ringChar_of_prime_eq_zero (Fact.out (p := p.Prime))
    (by simpa only [map_natCast,map_zero] using congrArg f (CharP.cast_eq_zero (ZMod p) p))
  have hh : (-(3:F))^(p-1)=1 := by
    have e := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (odd_zmod hp).2)
    simpa only [map_ofNat,map_neg,map_pow,map_one] using congrArg f e
  have eq : p^2/2=(p-1)*((p+1)/2) := by
    obtain ⟨m,hm⟩ := (Fact.out (p := p.Prime)).odd_of_ne_two (by omega)
    rw [hm,show 2*m+1-1=2*m by omega,show (2*m+1+1)/2=m+1 by omega]
    have e : (2*m+1)^2 = 2*(2*m*(m+1))+1 := by ring
    omega
  have hs : IsSquare (-(3:F)) := by
    rw [FiniteField.isSquare_iff (by omega) (neg_ne_zero.mpr h3),hc,eq,pow_mul,hh,one_pow]
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
  have ht : ∃ t : F, ∀ z : F, z^2 ≠ t := by
    by_contra! h
    have inj : Function.Injective (fun z : F => z^2) :=
      Finite.injective_iff_surjective.mpr h
    have e : (1:F) = -1 := inj (by simp)
    exact h2 (by linear_combination e)
  obtain ⟨t,ht⟩ := ht
  exact ⟨h2,h3,s,t,hs.symm,ht⟩

theorem double_field {p : ℕ} [Fact p.Prime] :
    ∃ E : GaloisField p 2 ≃ₗ[ZMod p] (Fin 2 → ZMod p), Function.Injective E := by
  let e := LinearEquiv.ofFinrankEq (R := ZMod p) (GaloisField p 2) (Fin 2 → ZMod p)
    (by rw [GaloisField.finrank p (by decide : 2 ≠ 0),Module.finrank_pi,Fintype.card_fin])
  exact ⟨e,e.injective⟩

end ZHex

namespace ZHex

theorem two_words {p k m l : ℕ} [Fact p.Prime] (hb : (2*m)^k ≤ p) :
    ∃ f : ↥(Behrend.sphere (2*k) m l) → GaloisField p 2,
      Function.Injective f ∧ ∀ x y z, f x + f z = f y + f y → x = y := by
  obtain ⟨E,_⟩ := double_field (p := p)
  let B := Behrend.sphere (2*k) m l
  let e : (Fin 2 × Fin k) ≃ Fin (2*k) := Fintype.equivFinOfCardEq (by simp)
  let row : ↥B → Fin 2 → Fin k → ℕ := fun x j i => x.val (e (j,i))
  let D : ↥B → Fin 2 → ℕ := fun x j => Behrend.map (2*m) (row x j)
  let f : ↥B → GaloisField p 2 := fun x => E.symm (fun j => D x j)
  have h0 : ∀ x y : ↥B, ∀ j, ∀ i, (row x j + row y j) i < 2*m := by
    intro x y j i
    have hx := Behrend.mem_box.mp (Behrend.sphere_subset_box x.property) (e (j,i))
    have hy := Behrend.mem_box.mp (Behrend.sphere_subset_box y.property) (e (j,i))
    change x.val (e (j,i))+y.val (e (j,i)) < 2*m
    omega
  have h1 : ∀ x y : ↥B, ∀ j, D x j + D y j < p := by
    intro x y j
    unfold D
    rw [← map_add]
    exact (pack_bound (h0 x y j)).trans_le hb
  have ha : ∀ x y z : ↥B, f x + f z = f y + f y → x = y := by
    intro x y z h
    have hx := congrArg E h
    simp only [f,map_add,LinearEquiv.apply_symm_apply] at hx
    apply Subtype.ext
    apply Behrend.threeAPFree_sphere x.property y.property z.property
    funext i
    obtain ⟨⟨j,u⟩,rfl⟩ := e.surjective i
    have h2 := congrArg ZMod.val (congrFun hx j)
    simp only [Pi.add_apply,← Nat.cast_add,ZMod.val_natCast_of_lt (h1 x z j),
      ZMod.val_natCast_of_lt (h1 y y j)] at h2
    have h3 : row x j + row z j = row y j + row y j := by
      apply Behrend.map_injOn (d := 2*m) (h0 x z j) (h0 y y j)
      rw [map_add,map_add]
      exact h2
    exact congrFun h3 u
  exact ⟨f,fun x y h => ha x y x (by rw [h]),ha⟩

end ZHex

namespace ZHex

theorem expand {p N : ℕ} [Fact p.Prime] {X ι : Type} [Fintype X] [Fintype ι]
    (f : X → ι → GaloisField p 2)
    (hf : ∀ a a' b b' c c' : X,
      f a + f a' = f b + f b' → f a + f a' = f c + f c' →
      f a + f b + f c = f a' + f b' + f c' → a = a') (hn : (3*p)^(Fintype.card ι*2) ≤ N) :
    Fintype.card X ≤ r N := by
  obtain ⟨e,he⟩ := double_field (p := p)
  let G : X → ι × Fin 2 → ZMod p := fun x i => e (f x i.1) i.2
  refine pack G ?_ (by simpa using hn)
  intro a a' b b' c c' h1 h2 h3
  apply hf a a' b b' c c'
  · funext i
    apply he
    simp only [Pi.add_apply,map_add]
    exact funext (fun j => congrFun h1 (i,j))
  · funext i
    apply he
    simp only [Pi.add_apply,map_add]
    exact funext (fun j => congrFun h2 (i,j))
  · funext i
    apply he
    simp only [Pi.add_apply,map_add]
    exact funext (fun j => congrFun h3 (i,j))

theorem field_bound {p k m l N : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hb : (2*m)^k ≤ p) (hN : (3*p)^8 ≤ N) :
    (Behrend.sphere (2*k) m l).card * p^4 ≤ r N := by
  classical
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p 2) = p^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p 2 (by decide)]
  obtain ⟨h2,h3,s,t,hs,ht⟩ := cross_root hp hc
  let B := Behrend.sphere (2*k) m l
  obtain ⟨f,hinj,ha⟩ := two_words (l := l) hb
  let F : ↥B → Unit → GaloisField p 2 := fun a _ => f a
  let G : ↥B → Unit → GaloisField p 2 := fun a _ => f a ^ 3
  have h : Function.Injective F := fun _ _ e => hinj (congrFun e ())
  obtain ⟨H,hH⟩ := twisted_graph h2 h3 ht hs F G h (fun a a' b b' c c' h1 h2 h3' h4 =>
    cubic_test h3 f hinj ha a a' b b' c c' (congrFun h1 ()) (congrFun h2 ())
      (congrFun h3' ()) (congrFun h4 ()))
  have h0 := expand H hH (N := N) (by simpa using hN)
  simpa [B,hc,show p^4 = p^2*p^2 by ring] using h0

theorem free_parameter {p k m N : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hk : 0 < k) (hm : 0 < m) (hb : (2*m)^k ≤ p) (hN : (3*p)^8 ≤ N) :
    m^(2*k) * p^4 ≤ r N * (2*k * m^2) := by
  obtain ⟨l,h⟩ := Behrend.exists_large_sphere (2*k) m
  have h1 : m^(2*k) ≤ (Behrend.sphere (2*k) m l).card * (2*k*m^2) := by
    exact_mod_cast (div_le_iff₀ (by positivity)).mp h
  calc
    _ ≤ (Behrend.sphere (2*k) m l).card * (2*k*m^2) * p^4 :=
      Nat.mul_le_mul_right _ h1
    _ = (Behrend.sphere (2*k) m l).card * p^4 * (2*k*m^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (field_bound hp hb hN)

theorem bertrand_parameter {k m N : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hb : 3 ≤ (2*m)^k) (hn : (6*(2*m)^k)^8 ≤ N) :
    m^(2*k) * ((2*m)^k)^4 ≤ r N * (2*k * m^2) := by
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul ((2*m)^k) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  apply le_trans _ (free_parameter (hb.trans_lt h1) hk hm h1.le
    (le_trans (Nat.pow_le_pow_left (show 3*p ≤ 6*(2*m)^k by omega) 8) hn))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1.le _)

end ZHex

namespace ZHex

theorem large_enough {k : ℕ} (hk : 4 ≤ k) : (6*(2*k)^k)^8 ≤ 2^(8*k^2) := by
  have e : 4*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have a : 6 ≤ 2^k := by omega
  have b : 6*(2*k)^k ≤ (2^k)^k := by
    calc
      _ ≤ 2^k*(2*k)^k := Nat.mul_le_mul_right _ a
      _ = (4*k)^k := by rw [← mul_pow]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_left e k
  calc
    _ ≤ ((2^k)^k)^8 := Nat.pow_le_pow_left b _
    _ = _ := by rw [← pow_mul,← pow_mul]; ring_nf

theorem brackets {u w : ℕ} (h : u ≠ 0) {b : ℕ} (hb : 0 < b) :
    (b*(Nat.nthRoot u w / b))^u ≤ w ∧ w < (b*(Nat.nthRoot u w / b + 1))^u := by
  constructor
  · exact (Nat.le_nthRoot_iff h).mp (Nat.mul_div_le _ _)
  · apply lt_of_not_ge
    intro ha
    have := (Nat.le_nthRoot_iff h).mpr ha
    rw [mul_comm] at this
    exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le hb).mpr this)

theorem pick_radix {N k : ℕ} (hk : 4 ≤ k) (hN : 2^(8*k^2) ≤ N) :
    ∃ p m : ℕ, p.Prime ∧ 3 < p ∧ k ≤ m ∧ (2*m)^k ≤ p ∧ (3*p)^8 ≤ N ∧
      N < (6*p)^8 ∧ N < (6*(2*m+2)^k)^8 := by
  let q := Nat.nthRoot 8 N / 6
  have hq : (2*k)^k ≤ q := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
    rw [mul_comm]
    exact (Nat.le_nthRoot_iff (by decide : (8 : ℕ) ≠ 0)).mpr ((large_enough hk).trans hN)
  have q4 : 4 ≤ q := calc
    _ ≤ (2*k)^1 := by rw [pow_one]; omega
    _ ≤ (2*k)^k := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hq
  obtain ⟨hlo,hhi⟩ : (6*q)^8 ≤ N ∧ N < (6*(q+1))^8 :=
    brackets (by decide) (by decide)
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  let m := Nat.nthRoot k q / 2
  obtain ⟨h3,h4⟩ : (2*m)^k ≤ q ∧ q < (2*(m+1))^k := brackets (by omega) (by decide)
  have h5 : k ≤ m := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [mul_comm]
    exact (Nat.le_nthRoot_iff (by omega)).mpr hq
  refine ⟨p,m,hp,by omega,h5,h3.trans h1.le,?_,?_,?_⟩
  · exact (Nat.pow_le_pow_left (show 3*p ≤ 6*q by omega) _).trans hlo
  · exact hhi.trans_le (Nat.pow_le_pow_left (by omega) _)
  · rw [show 2*(m+1) = 2*m+2 by ring] at h4
    exact hhi.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 h4) _)

end ZHex

namespace ZHex

theorem round_loss {k m : ℝ} (hk : 0 < k) (hm : k ≤ m) :
    k * Real.log (2*m+2) ≤ k * Real.log (2*m) + 1 := by
  have h := hk.trans_le hm
  have a := Real.log_le_sub_one_of_pos (x := (2*m+2)/(2*m)) (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at a
  have eq : (2*m+2)/(2*m) - 1 = 1/m := by field_simp; ring
  rw [eq] at a
  have b : k*(1/m) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_iff₀ h,one_mul]; exact hm
  linarith only [(mul_le_mul_of_nonneg_left a hk.le).trans b]

theorem collect_loss {k m L P R : ℝ} (hk : 0 < k) (hm : k ≤ m)
    (h1 : 2*k*Real.log m + 4*P ≤ R + (Real.log (2*k) + 2*Real.log m))
    (h2 : L ≤ 8*(Real.log 6 + P)) (h3 : L ≤ 8*(Real.log 6 + k*Real.log (2*m+2)))
    (h4 : 8*(k*Real.log (2*m)) ≤ L) :
    3/4*L ≤ R + Real.log (2*k) + 6*Real.log 6 + 2 + (2*(k-1)*Real.log 2 + L/(4*k)) := by
  have a : 2*Real.log (2*m) ≤ L/(4*k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h4]
  have b := round_loss hk hm
  have : 0 < m := hk.trans_le hm
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) this.ne'] at a b
  linarith only [h1,h2,h3,a,b]

theorem log_parameter {N k : ℕ} (hk : 4 ≤ k) (hN : 2^(8*k^2) ≤ N) :
    0 < r N ∧ 3/4*Real.log N ≤ Real.log (r N) + Real.log (2*(k:ℝ)) + 6*Real.log 6 + 2 +
      (2*((k:ℝ)-1)*Real.log 2 + Real.log N/(4*k)) := by
  obtain ⟨p,m,hp,hp3,hm,hb,hn,hu,hv⟩ := pick_radix hk hN
  have k0 : 0 < k := by omega
  have m0 : 0 < m := by omega
  have p0 := hp.pos
  have n0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have : Fact p.Prime := ⟨hp⟩
  have hw := free_parameter hp3 k0 m0 hb hn
  have r0 : 0 < r N := by
    by_contra! h
    have : 0 < m^(2*k)*p^4 := by positivity
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hw
    omega
  have h1 : (m:ℝ)^(2*k)*p^4 ≤ (r N:ℝ)*(2*k*m^2) := by exact_mod_cast hw
  have h2 : (N:ℝ) ≤ (6*(p:ℝ))^8 := by exact_mod_cast hu.le
  have h3 : (N:ℝ) ≤ (6*(2*(m:ℝ)+2)^k)^8 := by exact_mod_cast hv.le
  have h4 : ((2*(m:ℝ))^k)^8 ≤ (N:ℝ) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_left (show (2*m)^k ≤ 3*p by omega) 8) hn
  refine ⟨r0,collect_loss (P := Real.log p) (m := m) (by positivity) (by exact_mod_cast hm) ?_ ?_ ?_ ?_⟩
  · have e := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at e
    push_cast at e
    exact e
  · have e := Real.log_le_log (by positivity) h2
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at e
    push_cast at e
    exact e
  · have e := Real.log_le_log (by positivity) h3
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at e
    push_cast at e
    exact e
  · have e := Real.log_le_log (by positivity) h4
    rw [Real.log_pow,Real.log_pow] at e
    push_cast at e
    exact e

end ZHex

namespace ZHex

theorem round_dimension {t k : ℝ} (hk : 4 ≤ k) (ha : k ≤ t) (hb : t < k+1) :
    2*(k-1)*Real.log 2 + 8*t^2*Real.log 2/(4*k) ≤ 4*t*Real.log 2 := by
  have h : (t-k)^2 ≤ k := by nlinarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h hl.le]

theorem choose_dimension {N : ℕ} (hN : 2^128 ≤ N) :
    let t := Real.sqrt (Real.log N/(8*Real.log 2))
    4 ≤ t ∧ Real.log N = 8*t^2*Real.log 2 ∧ 2^(8*⌊t⌋₊^2) ≤ N := by
  intro t
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e := Real.log_le_log (by positivity) (show (2:ℝ)^128 ≤ N by exact_mod_cast hN)
  rw [Real.log_pow] at e
  push_cast at e
  have he : 16 ≤ Real.log N/(8*Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs : t^2 = Real.log N/(8*Real.log 2) := Real.sq_sqrt (by linarith)
  have hL : Real.log N = 8*t^2*Real.log 2 := by rw [hs]; field_simp
  refine ⟨by nlinarith,hL,?_⟩
  suffices (2:ℝ)^(8*⌊t⌋₊^2) ≤ N by exact_mod_cast this
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
  push_cast
  rw [hL]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le ht) 2) (by norm_num)) h2.le

theorem optimized_loss {N : ℕ} (hN : 2^128 ≤ N) :
    let t := Real.sqrt (Real.log N/(8*Real.log 2))
    0 < r N ∧ 3/4*Real.log N ≤ Real.log (r N) + Real.log (2*t) + 6*Real.log 6 + 2 +
      Real.sqrt (2*Real.log 2*Real.log N) := by
  intro t
  obtain ⟨(ht : 4 ≤ t),hL,hkN⟩ := choose_dimension hN
  let k := ⌊t⌋₊
  have hk : 4 ≤ k := Nat.le_floor (by norm_num; exact ht)
  have ht0 : 0 ≤ t := by linarith
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : (k:ℝ) ≤ t := Nat.floor_le ht0
  have he : Real.sqrt (2*Real.log 2*Real.log N) = 4*t*Real.log 2 := by
    have hn : 0 ≤ Real.log N := by rw [hL]; positivity
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [hL]
    ring
  have hd := round_dimension hk' ha (Nat.lt_floor_add_one t)
  rw [← show Real.log N = 8*t^2*Real.log 2 from hL,← he] at hd
  obtain ⟨hr,hh⟩ := log_parameter hk hkN
  have hf := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
  exact ⟨hr,by linarith only [hh,hd,hf]⟩

theorem uniform_improved {N : ℕ} (hN : 2^128 ≤ N) :
    (N:ℝ)^((3:ℝ)/4) * Real.exp (-Real.sqrt (2*Real.log 2*Real.log N)) /
      (6^6 * Real.exp 2 * (2*Real.sqrt (Real.log N/(8*Real.log 2)))) ≤ (r N:ℝ) := by
  let t := Real.sqrt (Real.log N/(8*Real.log 2))
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) (choose_dimension hN).1
  obtain ⟨hr,h⟩ := optimized_loss hN
  change _ / (6^6 * Real.exp 2 * (2*t)) ≤ _
  rw [div_le_iff₀ (by positivity),← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  push_cast
  linarith only [h]

end ZHex

namespace ZHex

theorem exp_cost {L : ℝ} (hl : 0 < L) :
    let t := Real.sqrt (L/(8*Real.log 2))
    (6^6 * Real.exp 2 * (2*t))*Real.exp (Real.sqrt (2*Real.log 2*L)) ≤
    (4*8^6)*Real.exp (4/3*Real.sqrt L) := by
  intro t
  have log2 := Real.log_two_gt_d9
  have h2 : 0 < Real.log 2 := by linarith
  have hs : t ≤ 43/100*Real.sqrt L := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt hl.le,div_le_iff₀ (by positivity)]
    nlinarith only [hl,mul_lt_mul_of_pos_left log2 hl]
  have ha : Real.sqrt (2*Real.log 2*L) ≤ 118/100*Real.sqrt L := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt hl.le]
    linarith only [hl,mul_lt_mul_of_pos_left Real.log_two_lt_d9 hl]
  have hb : t/3 + Real.sqrt (2*Real.log 2*L) ≤ 4/3*Real.sqrt L := by
    linarith only [hs,ha,Real.sqrt_nonneg L]
  have hc : 2*t ≤ 6 * Real.exp (t/3-1) := by linarith only [Real.add_one_le_exp (t/3-1)]
  have hd : (6:ℝ)^6 * 6 * Real.exp 1 ≤ 4*8^6 := by linarith only [Real.exp_one_lt_d9]
  calc
    _ ≤ (6^6 * Real.exp 2 * (6 * Real.exp (t/3-1)))*Real.exp (Real.sqrt (2*Real.log 2*L)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = (6^6 * 6 * Real.exp 1)*Real.exp (t/3 + Real.sqrt (2*Real.log 2*L)) := by
      rw [Real.exp_add (t/3),Real.exp_sub,show Real.exp 2 = Real.exp 1 * Real.exp 1 by
        rw [← Real.exp_add]; norm_num]
      field_simp
    _ ≤ _ := mul_le_mul hd (Real.exp_le_exp.mpr hb) (by positivity) (by norm_num)

theorem large_simple {N : ℕ} (hN : 2^128 ≤ N) :
    (N:ℝ)^((3:ℝ)/4) * Real.exp (-(4/3)*Real.sqrt (Real.log N)) / (4*8^6) ≤ (r N:ℝ) := by
  let t := Real.sqrt (Real.log N/(8*Real.log 2))
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) (choose_dimension hN).1
  have hn : 1 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < (2:ℕ)^128) hN
  have h := exp_cost (Real.log_pos hn)
  apply le_trans _ (uniform_improved hN)
  change _ ≤ _ / (6^6 * Real.exp 2 * (2*t))
  rw [neg_mul,Real.exp_neg,Real.exp_neg,← div_eq_mul_inv,← div_eq_mul_inv,div_div,div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [mul_comm,mul_comm (Real.exp _)]
  exact h

end ZHex

namespace ZHex

theorem middle_power {N : ℕ} (hN : 24^8 ≤ N) : N^5 ≤ (r N * (4*8^6))^8 := by
  let q := Nat.nthRoot 8 N / 6
  have hq : 4 ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
    ((Nat.le_nthRoot_iff (by decide : (8:ℕ) ≠ 0)).mpr hN)
  obtain ⟨hlo,hhi⟩ : (6*q)^8 ≤ N ∧ N < (6*(q+1))^8 := brackets (by decide) (by decide)
  obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  let m := Nat.nthRoot 2 q / 2
  obtain ⟨h3,h4⟩ : (2*m)^2 ≤ q ∧ q < (2*(m+1))^2 := brackets (by decide) (by decide)
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((Nat.le_nthRoot_iff (by decide : (2:ℕ) ≠ 0)).mpr hq)
  have h5 : q ≤ 16*m^2 := calc
    _ ≤ (2*(m+1))^2 := h4.le
    _ ≤ (4*m)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  have : Fact p.Prime := ⟨hp⟩
  have b := free_parameter (show 3 < p by omega) (by decide : 0 < 2) hm (h3.trans h1.le)
    ((Nat.pow_le_pow_left (show 3*p ≤ 6*q by omega) _).trans hlo)
  have c : m^2*p^4 ≤ r N*4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
    convert b using 1 <;> ring
  have d : N ≤ (8*q)^8 := hhi.le.trans (Nat.pow_le_pow_left (by omega) _)
  have e : N ≤ (6*p)^8 := hhi.le.trans (Nat.pow_le_pow_left (by omega) _)
  have f : 8*q * (6*p)^4 ≤ r N * (4*8^6) := by
    calc
      _ ≤ 8*(16*m^2)*(6*p)^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)
      _ = 165888 * (m^2*p^4) := by ring
      _ ≤ 165888 * (r N*4) := Nat.mul_le_mul_left _ c
      _ = r N * 663552 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
  calc
    _ = N*N^4 := by ring
    _ ≤ (8*q)^8 * ((6*p)^8)^4 := Nat.mul_le_mul d (Nat.pow_le_pow_left e _)
    _ = (8*q * (6*p)^4)^8 := by rw [mul_pow (8*q),← pow_mul,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left f _

theorem medium_simple {N : ℕ} (hN : 24^8 ≤ N) (hN' : N ≤ 2^128) :
    (N:ℝ)^((3:ℝ)/4) * Real.exp (-(4/3)*Real.sqrt (Real.log N)) / (4*8^6) ≤ (r N:ℝ) := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < (24:ℕ)^8) hN
  have hn' : (N:ℝ) ≤ 2^128 := by exact_mod_cast hN'
  have h0 : (0:ℝ) < N := by linarith
  have hl := Real.log_pos hn
  have e : (N:ℝ)^5 ≤ ((r N:ℝ)*(4*8^6))^8 := by exact_mod_cast middle_power hN
  have er : (0:ℝ) < r N * (4*8^6) := by
    have : (0:ℝ) < ((r N:ℝ)*(4*8^6))^8 := lt_of_lt_of_le (by positivity) e
    by_contra! h
    have : (r N:ℝ)*(4*8^6) = 0 := le_antisymm h (by positivity)
    simp_all
  have w := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Real.log_pow] at w
  push_cast at w
  have v := Real.log_le_log h0 hn'
  rw [Real.log_pow] at v
  push_cast at v
  have hs : Real.sqrt (Real.log N) ≤ 32/3 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [v,Real.log_two_lt_d9]⟩
  rw [div_le_iff₀ (by norm_num),← Real.log_le_log_iff (by positivity) er,
    Real.log_mul (by positivity) (by positivity),Real.log_rpow h0,Real.log_exp]
  have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Real.log N))
  rw [← sq,Real.sq_sqrt hl.le] at hh
  change 5 * Real.log N ≤ 8 * Real.log ((r N:ℝ) * (4 * 8 ^ 6)) at w
  linear_combination w/8 + hh/8

end ZHex

namespace ZHex

theorem small_simple {N : ℕ} (hN : 0 < N) (hN' : N ≤ 24^8) :
    (N:ℝ)^((3:ℝ)/4) * Real.exp (-(4/3)*Real.sqrt (Real.log N)) / (4*8^6) ≤ (r N:ℝ) := by
  have hr : 1 ≤ r N := by
    simpa using lower (N := N) (A := {1}) (by simp; omega) (by
      intro h
      obtain ⟨x,hx,y,hy,_,_,_,_,_,_,_,_,_,_,_,he⟩ := six_to_balance h
      exact he ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
  have h0 : (0:ℝ) < N := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have v := Real.log_le_log h0
    (show (N:ℝ) ≤ 2^37 by exact_mod_cast hN'.trans (by decide : (24:ℕ)^8 ≤ 2^37))
  rw [Real.log_pow] at v
  push_cast at v
  have hs : Real.sqrt (Real.log N) ≤ 6 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [v,Real.log_two_lt_d9]⟩
  have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Real.log N))
  rw [← sq,Real.sq_sqrt hl] at hh
  apply le_trans _ (show (1:ℝ) ≤ r N by exact_mod_cast hr)
  rw [div_le_iff₀ (by norm_num),one_mul,show (4:ℝ)*8^6 = 2^20 by norm_num,
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow h0,Real.log_exp,Real.log_pow]
  push_cast
  linear_combination 2/9*hh + 19/36*v + 17/36*h2.le

/-- An explicit bound valid on the entire range, improving the coefficient 2 to 4/3. -/
theorem all_intervals {N : ℕ} (hN : 0 < N) :
    (N:ℝ)^((3:ℝ)/4) * Real.exp (-(4/3)*Real.sqrt (Real.log N)) / (4*8^6) ≤ (r N:ℝ) := by
  rcases le_total N (24^8) with h|h
  · exact small_simple hN h
  rcases le_total N (2^128) with h'|h'
  · exact medium_simple h h'
  · exact large_simple h'

end ZHex

namespace ZHex

theorem short_norm {p : ℕ} [NeZero p] {a b : ZMod p}
    (ha : 4*a.val < p) (hb : 4*b.val < p) (hne : a-b ≠ 0) :
    min (a-b).val (-(a-b)).val = ((a.val:ℤ)-b.val).natAbs := by
  have : NeZero (a-b) := ⟨hne⟩
  have : NeZero (b-a) := ⟨fun h => hne (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)⟩
  rcases le_total b.val a.val with h|h
  · rw [ZMod.val_neg_of_ne_zero,ZMod.val_sub h,← Int.natAbs_neg,neg_sub,
      Int.natAbs_natCast_sub_natCast_of_le h]
    omega
  · rw [neg_sub,show a-b = -(b-a) by abel,ZMod.val_neg_of_ne_zero,ZMod.val_sub h,
      Int.natAbs_natCast_sub_natCast_of_le h]
    omega

theorem val_min {x y z : ℤ} (hx : x ≠ 0) (h : x+y+z=0) :
    min (padicValInt 3 y) (padicValInt 3 z) ≤ padicValInt 3 x := by
  let m := min (padicValInt 3 y) (padicValInt 3 z)
  have hy := (padicValInt_dvd_iff (p := 3) m y).mpr (.inr (min_le_left _ _))
  have hz := (padicValInt_dvd_iff (p := 3) m z).mpr (.inr (min_le_right _ _))
  have hx' : ((3:ℕ):ℤ)^m ∣ x := by rw [show x = -(y+z) by omega]; exact dvd_neg.mpr (dvd_add hy hz)
  exact ((padicValInt_dvd_iff m x).mp hx').resolve_left hx

theorem ternary_split {p : ℕ} [NeZero p] {a a' b b' c c' : ZMod p}
    (ha : 4*a.val < p) (ha' : 4*a'.val < p) (hb : 4*b.val < p) (hb' : 4*b'.val < p)
    (hc : 4*c.val < p) (hc' : 4*c'.val < p)
    (h : a+b+c=a'+b'+c') (hx : a-a' ≠ 0) (hy : b-b' ≠ 0) (hz : c-c' ≠ 0) :
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let X := v (a-a')
    let Y := v (b-b')
    let Z := v (c-c')
    X = Y ∧ Y = Z ∨ X > Y ∧ Y = Z ∨ Y > X ∧ X = Z ∨ Z > X ∧ X = Y := by
  dsimp only
  rw [short_norm ha ha' hx,short_norm hb hb' hy,short_norm hc hc' hz]
  let x := (a.val:ℤ) - a'.val
  let y := (b.val:ℤ) - b'.val
  let z := (c.val:ℤ) - c'.val
  have h1 : x ≠ 0 := by
    intro h
    exact hx (sub_eq_zero.mpr (ZMod.val_injective p (by unfold x at h; omega)))
  have h2 : y ≠ 0 := by
    intro h
    exact hy (sub_eq_zero.mpr (ZMod.val_injective p (by unfold y at h; omega)))
  have h3 : z ≠ 0 := by
    intro h
    exact hz (sub_eq_zero.mpr (ZMod.val_injective p (by unfold z at h; omega)))
  have ht : (a.val:ℤ)+b.val+c.val=(a'.val:ℤ)+b'.val+c'.val := by
    apply small_eq (p := p) (by omega) (by omega) (by omega) (by omega)
    simpa only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] using h
  have he : x+y+z=0 := by unfold x y z; omega
  have u := val_min h1 he
  have w := val_min h2 (show y+x+z=0 by omega)
  have f := val_min h3 (show z+x+y=0 by omega)
  unfold padicValInt at u w f
  unfold x y z at u w f
  omega

end ZHex

namespace ZHex

theorem paired_zero {p d : ℕ} {B : Finset (Fin d → ZMod p)}
    (ha : ∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i)
    {a a' b b' : Fin d → ZMod p} (hA : a ∈ B) (hA' : a' ∈ B) (hB : b ∈ B)
    (ht : a+a' = b+b') {i : Fin d} (hz : (b-b') i = 0) : (a-a') i = 0 := by
  have h : a i+a' i=b i+b i := (congrFun ht i).trans
    (congrArg (b i + ·) (sub_eq_zero.mp (show b i-b' i=0 from hz)).symm)
  have he := ha i a hA b hB a' hA' h
  rw [Pi.sub_apply,he,ha i a' hA' b hB a hA ((add_comm _ _).trans h),sub_self]

theorem put_first {p d : ℕ} [NeZero p] :
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let T := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) = v (y i) ∧ v (y i) = v (z i)
    let U := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) > v (y i) ∧ v (y i) = v (z i)
    (∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      U (a-a') (b-b') (c-c') → (a-a')*(b-b')*(c-c') ∈ D) → ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      (¬ T (a-a') (b-b') (c-c')) → (a-a')*(b-b')*(c-c') ∈ D := by
  classical
  intro v T U
  rintro ⟨B,D,hb,hs,ha,h0,hd,hc,H⟩
  refine ⟨B,D,hb,hs,ha,h0,hd,hc,?_⟩
  intro a hA a' hA' b hB b' hB' c hC c' hC' h1 h2 h3 h4 hn
  by_cases z : a-a'=0
  · rwa [z,zero_mul,zero_mul]
  have he : ∃ j, (a-a') j ≠ 0 := by
    by_contra! h
    exact z (funext h)
  let S := univ.filter fun j => (a-a') j ≠ 0
  have ne : S.Nonempty := by
    obtain ⟨j,hj⟩ := he
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := S.min' ne
  have e : (a-a') i ≠ 0 := (mem_filter.mp (min'_mem _ ne)).2
  have f : ∀ j, j < i → (a-a') j = 0 := by
    intro j hj
    by_contra h
    exact hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have ey := mt (paired_zero ha hA hA' hB h1 (i := i)) e
  have ez := mt (paired_zero ha hA hA' hC h2 (i := i)) e
  rcases ternary_split (hs _ hA i) (hs _ hA' i) (hs _ hB i) (hs _ hB' i)
    (hs _ hC i) (hs _ hC' i) (congrFun h3 i) e ey ez with t|t|t|t
  · exact False.elim (hn ⟨i,e,f,t⟩)
  · exact H _ hA _ hA' _ hB _ hB' _ hC _ hC' h1 h2 h3 h4 ⟨i,e,f,t⟩
  · rw [mul_comm (a-a') (b-b')]
    refine H _ hB _ hB' _ hA _ hA' _ hC _ hC' h1.symm (h1.symm.trans h2) ?_ ?_
      ⟨i,ey,fun j hj => paired_zero ha hB hB' hA h1.symm (f j hj),t⟩
    · rw [add_comm b,add_comm b']; exact h3
    · simpa only [mul_comm (b _ - b' _) (a _ - a' _)] using h4
  · rw [mul_comm _ (c-c'),← mul_assoc]
    refine H _ hC _ hC' _ hA _ hA' _ hB _ hB' h2.symm (h2.symm.trans h1) ?_ ?_
      ⟨i,ez,fun j hj => paired_zero ha hC hC' hA h2.symm (f j hj),t⟩
    · rw [add_assoc,add_comm c,add_assoc c',add_comm c']; exact h3
    · simpa only [mul_assoc,mul_left_comm,mul_comm] using h4

end ZHex

open ZHex

/-- The first nonconstant coordinate first splits three against three. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let T := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) = v (y i) ∧ v (y i) = v (z i)
    ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      T (a-a') (b-b') (c-c') → (a-a')*(b-b')*(c-c') ∈ D

/-- The first nonconstant coordinate first splits into three pairs, with a and a' closest in the ternary metric. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let T := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) > v (y i) ∧ v (y i) = v (z i)
    ∃ B D : Finset (Fin d → ZMod p), p^(d-1) ≤ B.card ∧
      (∀ x ∈ B, ∀ i, 4*(x i).val < p) ∧
      (∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x i + z i = y i + y i → x i = y i) ∧
      0 ∈ D ∧ (∀ x ∈ D, ∀ t : ZMod p, t • x ∈ D) ∧ D.card ≤ p^2 ∧
      ∀ a ∈ B, ∀ a' ∈ B, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ B, ∀ c' ∈ B,
      a+a'=b+b' → a+a'=c+c' → a+b+c=a'+b'+c' →
      (∑ i, (a i-a' i)*(b i-b' i)*(c i-c' i)) = 0 →
      T (a-a') (b-b') (c-c') → (a-a')*(b-b')*(c-c') ∈ D

theorem necessity (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (1-ε) ≤ (r N : ℝ)) :
    H1 ∧ H2 := by
  constructor
  · intro d hd
    obtain ⟨P,hP⟩ := reverse_test h hd
    refine ⟨P,fun p hp he => ?_⟩
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let T := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) = v (y i) ∧ v (y i) = v (z i)
    exact hP p hp he T
  · intro d hd
    obtain ⟨P,hP⟩ := reverse_test h hd
    refine ⟨P,fun p hp he => ?_⟩
    let v := fun x : ZMod p => padicValNat 3 (min x.val (-x).val)
    let T := fun x y z : Fin d → ZMod p =>
      ∃ i, x i ≠ 0 ∧ (∀ j, j < i → x j = 0) ∧ v (x i) > v (y i) ∧ v (y i) = v (z i)
    exact hP p hp he T

theorem main : H1 → H2 → type_of% @OMA.S_furedi_ruszinko_near_linear_six_point_avoidance.main := by
  intro h1 h2
  apply forward h1
  intro d hd
  obtain ⟨P,hP⟩ := h2 d hd
  refine ⟨P,fun p hp he => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact put_first (hP p hp he)

end OMA.R_furedi_ruszinko_near_linear_six_point_avoidance_R1
