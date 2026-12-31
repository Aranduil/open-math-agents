import OMAReductions.R_oeis_a345453_R1_H1_R1

-- Reduction oeis-a345453.R1.H1.R1.H2.R2 of step oeis-a345453.R1.H1.R1.H2
-- Credit: @minimumnz
-- Source: https://oeis.org/A345453 by Olivier Gérard
-- The proof uses @flash631's support_bound, embed_orbit, derangement_bound
-- and layer_recurrence, and the decoding lemmas by @jh005479-sudo.
-- Compare @Ho2ru's paper argument for a strict prefix in note #2685713.
-- Here logarithmic interpolation of the support polynomials replaces the
-- prefix counting argument. For the support formula compare @bjquinn:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63cccbf61e94649ca4b1eece9101c2a5c094991b/reductions/oeis-a345453.R3.H3.R2.lean#L784
-- Source: https://lefttosolve.com/r/177395 for compress, supports and the
-- marked numerical test by @minimumnz. The mean premise is not used.

/-!
# A finite bound for the early optimist comparisons

If k ≥ 5811 and k(k+2) ≤ n+1 then T(n,k) < T(n,k+1) (quadratic).
This conclusion is unconditional and does not need the cap in the problem.

Write D(j,t) for the derangements of size j with sorting time t. Set
  W_t(x) = 1 + ∑_j choose(n,j) D(j,t) x^(n-j).
At x=1 this gives 1+T(n,t). At x+1 it is the same sum with T in
place of D. The additive one keeps the logarithms defined even for
empty levels. A move controlled by its pivot gives D(j,t+1) ≤ (j+1)T(j,t).
For the other direction the parent gives T(j,t) ≤ 2D(j+2,t+1).

Assume the comparison fails to be strict. Bound the log ratio of W_k
at 2 and 2r. Each step shifts the polynomial argument by one. The tangent
bound for log W_t(exp u) lets us restore the proportional interval at
every shift. At depth zero we compare two explicit powers. This yields

  n ≤ 4 log(n) (k+2) L (L+1),    L = max(6, log(k+2)),

when n ≥ 32768 and (k+2)^2 ≤ 2n. See bad_size and strict_prefix.
The two remaining hypotheses concern comparisons in finite ranges.
They do not assert any conjectural estimate on the mean fixed count.
-/

namespace OptimistShift
open OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open Finset
open scoped BigOperators Classical

/-- The depth and the induced active word can be recovered from any given
permutation. This direction uses the parent's orbit embedding and uniqueness
of extension by fixed letters. -/
theorem compress {n j k : ℕ} (e : Fin j ↪o Fin n) (g : Equiv.Perm (Fin n))
    (moved : ∀ y, y ∈ Set.range e ↔ g y ≠ y)
    (time : IsLeast {t : ℕ | (step^[t]) (fun x => g x) = id} k) :
    ∃ p : Equiv.Perm (Fin j), (IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧
      ∀ x, p x ≠ x) ∧ ∀ i, e (p i) = g (e i) := by
  have inRange (i : Fin j) : ∃ r, e r = g (e i) :=
    (moved _).mpr fun h => (moved _).mp ⟨i,rfl⟩ (g.injective h)
  choose a ha using inRange
  have inj : Function.Injective a := by
    intro x y he
    apply e.injective
    apply g.injective
    rw [← ha, ← ha, he]
  let p := Equiv.ofBijective a (Finite.injective_iff_bijective.mp inj)
  have eq (i) : e (p i) = g (e i) := ha i
  have der (i) : p i ≠ i := fun hi =>
    (moved _).mp ⟨i,rfl⟩ ((eq i).symm.trans (congrArg e hi))
  obtain ⟨u,hu,hout⟩ := embed_orbit p e
  have heq : u = g := by
    apply Equiv.ext
    intro x
    by_cases h : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      exact (hu 0 i).trans (eq i)
    · exact (hout 0 x h).trans (not_ne_iff.mp (fun hx => h ((moved _).mpr hx))).symm
  subst u
  have hit : {t : ℕ | (step^[t]) (fun x => p x) = id} =
      {t : ℕ | (step^[t]) (fun x => g x) = id} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      funext x
      by_cases hx : x ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hx
        rw [hu,h]
        rfl
      · exact hout t x hx
    · intro h
      funext i
      apply e.injective
      rw [← hu, h]
      rfl
  exact ⟨p,⟨hit.symm ▸ time,der⟩,eq⟩

/-- Exact positive binomial transform, including k = 0 and n = 0.
Compare OMA.R_oeis_a345453_R3_H3_R2.support_factor in the sibling reduction.
Here the inverse uses the parent orbit embedding directly. -/
theorem supports :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    ∀ n k, count n k = ∑ j ∈ range (n + 1), n.choose j * D j k := by
  intro D n k
  apply Nat.le_antisymm _ (support_bound n k)
  let L := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k
  let S (p : Equiv.Perm (Fin n)) := univ.filter fun x => p x ≠ x
  have fit : (L : Set _).MapsTo (fun p => (S p).card) (range (n+1)) := by
    intro p _
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (by simpa using card_le_univ (S p))
  change L.card ≤ _
  rw [card_eq_sum_card_fiberwise fit]
  apply sum_le_sum
  intro j _
  let A := L.filter fun p => (S p).card = j
  let B := (univ : Finset (Fin n)).powersetCard j
  let V := univ.filter fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x
  let R (s : ↥B) := s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2
  let b (p : ↥A) : ↥B := ⟨S p.val,mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp p.property).2⟩⟩
  have moves (p : ↥A) (y : Fin n) : y ∈ Set.range (R (b p)) ↔ p.val y ≠ y := by
    have he : Set.range (R (b p)) = (S p.val : Set (Fin n)) := range_orderEmbOfFin _ _
    rw [he]
    simp [S]
  have h (p : ↥A) : ∃ q : ↥V, ∀ i, R (b p) (q.val i) = p.val (R (b p) i) := by
    obtain ⟨q,hq,e⟩ := compress (R (b p)) p.val (moves p)
      (mem_filter.mp (mem_filter.mp p.property).1).2
    exact ⟨⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩,e⟩
  choose q hq using h
  let f (p : ↥A) : ↥B × ↥V := (b p,q p)
  have inj : Function.Injective f := by
    intro p r he
    have hb : b p = b r := congrArg Prod.fst he
    have hv : q p = q r := congrArg Prod.snd he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hc : x ∈ Set.range (R (b p))
    · obtain ⟨i,rfl⟩ := hc
      rw [← hq p, hb, hv, hq r]
    · have ho : x ∉ Set.range (R (b r)) := hb ▸ hc
      exact (not_ne_iff.mp (mt (moves p x).mpr hc)).trans
        (not_ne_iff.mp (mt (moves r x).mpr ho)).symm
  simpa only [A, B, D, V, Fintype.card_prod, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- A first move on a derangement is recoverable from its image and the
marked pivot. Allow an extra symbol for an empty list of slots. -/
theorem upper_layer (n k : ℕ) :
    (univ.filter fun p : Equiv.Perm (Fin n) =>
     IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} (k+1) ∧
     ∀ x, p x ≠ x).card ≤ (n+1) * count n k := by
  let A := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} (k+1) ∧ ∀ x, p x ≠ x
  let B := univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k
  let q (p : ↥A) : Equiv.Perm (Fin n) := Equiv.ofBijective (step (fun x => p.val x))
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨OptimistCodes.step_surjective p.val.surjective,rfl⟩)
  have fit (p : ↥A) : q p ∈ B := by
    have h := (mem_filter.mp p.property).2.1
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · change step^[k] (step (fun x => p.val x)) = id
      rw [← Function.iterate_succ_apply]
      exact h.1
    · intro t ht
      change step^[t] (step (fun x => p.val x)) = id at ht
      rw [← Function.iterate_succ_apply] at ht
      exact Nat.le_of_succ_le_succ (h.2 ht)
  let f (p : ↥A) : Option (Fin n) × ↥B :=
    ((List.finRange n).head?.map (fun x => p.val x),⟨q p,fit p⟩)
  have inj : Function.Injective f := by
    intro p r eq
    have full (w : ↥A) :
        ((List.finRange n).filter fun i => w.val i != i) = List.finRange n := by
      exact List.filter_eq_self.mpr fun x _ => by simp [(mem_filter.mp w.property).2.2 x]
    have same : (fun x => p.val x) = (fun x => r.val x) := by
      apply OptimistCodes.recover_step
      · exact (full p).trans (full r).symm
      · intro x hx
        have e : (List.finRange n).head? = some x := by rw [← full p]; exact hx
        have m : (List.finRange n).head?.map (fun i => p.val i) =
            (List.finRange n).head?.map (fun i => r.val i) := congrArg Prod.fst eq
        simpa only [e,Option.map_some,Option.some.injEq] using m
      · have e : q p = q r := congrArg (fun u : Option (Fin n) × ↥B => u.2.val) eq
        exact congrArg (fun v : Equiv.Perm (Fin n) => (fun x => v x)) e
    exact Subtype.ext (Equiv.ext (congrFun same))
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_coe, Fintype.card_fin,
    A, B, count] using Fintype.card_le_of_injective f inj


/-- A second binomial transform is translation by one. -/
theorem translate {D T : ℕ → ℕ}
    (h : ∀ i, T i = ∑ j ∈ range (i+1), i.choose j * D j) (n : ℕ) (x : ℝ) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ) * D j * (x+1)^(n-j)) =
    ∑ i ∈ range (n+1), (n.choose i : ℝ) * T i * x^(n-i) := by
  have expand (i : ℕ) (hi : i ≤ n) :
      (T i : ℝ) = ∑ j ∈ range (n+1), (i.choose j : ℝ) * D j := by
    rw [h]
    push_cast
    apply sum_subset (range_mono (by omega : i+1 ≤ n+1))
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega)]
    simp
  have swap : (∑ i ∈ range (n+1), (n.choose i : ℝ) * T i * x^(n-i)) =
        ∑ j ∈ range (n+1), ∑ i ∈ range (n+1),
          (n.choose i : ℝ) * (i.choose j * (D j : ℝ)) * x^(n-i) := by
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [expand i (mem_range_succ_iff.mp hi),mul_sum,sum_mul]
  rw [swap]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range_succ_iff.mp hj
  have off (i : ℕ) (hi : i ∈ range j) :
      (n.choose i : ℝ) * (i.choose j * (D j : ℝ)) * x^(n-i) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
    simp
  conv_rhs => rw [show n+1 = j+(n-j+1) by omega, sum_range_add]
  rw [sum_eq_zero off,zero_add,add_comm x 1, add_pow, mul_sum]
  apply sum_congr rfl
  intro r _
  have p : (n.choose (j+r) : ℝ) * (j+r).choose j =
      (n.choose j : ℝ) * (n-j).choose r := by
    exact_mod_cast (by rw [Nat.choose_mul (Nat.le_add_right j r),Nat.add_sub_cancel_left] :
      n.choose (j+r) * (j+r).choose j = n.choose j * (n-j).choose r)
  rw [one_pow, Nat.sub_add_eq]
  calc
    _ = (n.choose j : ℝ) * (n-j).choose r * D j * x^(n-j-r) := by ring
    _ = _ := by rw [← p]; ring

theorem raise_two {n i : ℕ} (h : i + 2 ≤ n) :
    (n.choose i : ℝ) ≤ (n:ℝ)^2 * n.choose (i+2) := by
  have one (r : ℕ) (hr : r+1 ≤ n) : n.choose r ≤ n * n.choose (r+1) := by
    calc
      _ = n.choose r * 1 := by simp
      _ ≤ n.choose r * (n-r) := Nat.mul_le_mul_left _ (by omega)
      _ = n.choose (r+1) * (r+1) := (Nat.choose_succ_right_eq n r).symm
      _ ≤ _ := by rw [mul_comm n]; exact Nat.mul_le_mul_left _ hr
  have q := (one i (by omega)).trans (Nat.mul_le_mul_left n (one (i+1) h))
  rw [pow_two,mul_assoc]
  exact_mod_cast q


/-- Shift a polynomial lower bound two slots at a cost bounded by 4n^3.
The two terminal coefficients are carried at the smaller argument y. -/
theorem lift_lower (n : ℕ) (T D : ℕ → ℕ) (layer : ∀ i, T i ≤ 2 * D (i+2))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : x^2 ≤ 2*(n:ℝ)) (hxy : x ≤ 2*y) :
    1 + (∑ i ∈ range (n+1), (n.choose i : ℝ) * T i * x^(n-i)) ≤
    4*(n:ℝ)^3 * (1 + ∑ i ∈ range (n+1), (n.choose i : ℝ) * D i * x^(n-i)) +
    2 * (1 + ∑ i ∈ range (n+1), (n.choose i : ℝ) * T i * y^(n-i)) := by
  let u (i : ℕ) : ℝ := (n.choose i : ℝ) * D i * x^(n-i)
  let w (t : ℝ) (i : ℕ) : ℝ := (n.choose i : ℝ) * T i * t^(n-i)
  have u0 (i) : 0 ≤ u i := by unfold u; positivity
  have h (i : ℕ) : w x i ≤ 4*(n:ℝ)^3 * u (2+i) + 2*w y i := by
    by_cases hi : i+2 ≤ n
    · apply le_add_of_le_of_nonneg _ (by unfold w; positivity)
      have d : (T i : ℝ) ≤ 2 * D (i+2) := by exact_mod_cast layer i
      have p : x^(n-i) = x^2 * x^(n-(i+2)) := by
        rw [← pow_add,show 2+(n-(i+2))=n-i by omega]
      unfold w u
      rw [add_comm 2 i,p]
      calc
        _ ≤ ((n:ℝ)^2 * n.choose (i+2)) * (2 * D (i+2)) * ((2*(n:ℝ)) * x^(n-(i+2))) := by
          have a := raise_two hi
          gcongr
        _ = _ := by ring
    · apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (u0 _))
      have d : x^(n-i) ≤ 2*y^(n-i) := by
        rcases show n-i = 0 ∨ n-i = 1 by omega with e|e
        · rw [e];norm_num
        · simpa only [e,pow_one] using hxy
      unfold w
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left d (by positivity)
  have hsum := sum_le_sum (s:=range (n+1)) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hsum
  have step : (∑ i ∈ range (n+1), u (2+i)) ≤ ∑ i ∈ range (n+1), u i := by
    have e : (∑ i ∈ range (n+1), u i) = ∑ i ∈ range (2+(n+1)), u i := by
      apply sum_subset (range_mono (by omega : n+1 ≤ 2+(n+1)))
      intro i _ hi
      have q : n < i := by simp only [mem_range] at hi; omega
      simp [u,Nat.choose_eq_zero_of_lt q]
    conv_rhs => rw [e,sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => u0 i)
  have g := hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left step
    (by positivity : (0:ℝ) ≤ 4*(n:ℝ)^3)) _)
  change 1 + (∑ i ∈ range (n+1), w x i) ≤
      4*(n:ℝ)^3 * (1 + ∑ i ∈ range (n+1), u i) +
      2 * (1 + ∑ i ∈ range (n+1), w y i)
  linarith only [g,show 0 ≤ (n:ℝ)^3 by positivity]

theorem lift_upper (n : ℕ) (T D : ℕ → ℕ)
    (layer : ∀ i, D i ≤ (i+1) * T i) {y : ℝ} (hy : 0 ≤ y) :
    1 + (∑ i ∈ range (n+1), (n.choose i : ℝ) * D i * y^(n-i)) ≤
    ((n:ℝ)+1) * (1 + ∑ i ∈ range (n+1), (n.choose i : ℝ) * T i * y^(n-i)) := by
  rw [mul_add,mul_one,mul_sum]
  refine add_le_add (by simp) (sum_le_sum ?_)
  intro i hi
  have b : (D i : ℝ) ≤ ((n:ℝ)+1) * T i := by
    exact_mod_cast (layer i).trans
      (Nat.mul_le_mul_right (T i) (Nat.succ_le_succ (mem_range_succ_iff.mp hi)))
  rw [← mul_assoc _ (_ * (T i : ℝ)),mul_left_comm _ (n.choose i : ℝ)]
  gcongr


open Real

/-- Supporting-line inequality for a polynomial with nonnegative coefficients
on the logarithmic scale. The constant term is augmented by one so that
empty levels present no problem. -/
theorem tangent (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (W : ℝ → ℝ) (hw : ∀ x, W x = 1 + ∑ i ∈ range (n+1), a i * x^(n-i))
    {z : ℝ} (hz : 0 < z) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ y : ℝ, 0 < y →
      m * (log y - log z) ≤ W z * (log (W y) - log (W z)) := by
  let m := ∑ i ∈ range (n+1), a i * z^(n-i) * ((n-i : ℕ) : ℝ)
  have m0 : 0 ≤ m := sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (ha i) (pow_nonneg hz.le _)) (Nat.cast_nonneg _)
  have pos (x : ℝ) (h : 0 < x) : 0 < W x := by
    rw [hw]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ =>
      mul_nonneg (ha i) (pow_nonneg h.le _))
  refine ⟨m, m0, ?_⟩
  intro y hy
  let b := W z / W y
  have b0 : 0 < b := div_pos (pos z hz) (pos y hy)
  have bl : log b = log (W z) - log (W y) :=
    log_div (pos z hz).ne' (pos y hy).ne'
  have single (r : ℕ) :
      z^r * log b + z^r * (r:ℝ) * (log y - log z) ≤ b * y^r - z^r := by
    have az : 0 < z^r := by positivity
    have ay : 0 < y^r := by positivity
    have h := log_le_sub_one_of_pos (div_pos (mul_pos b0 ay) az)
    rw [log_div (mul_pos b0 ay).ne' az.ne', log_mul b0.ne' ay.ne', log_pow, log_pow] at h
    have g := (le_div_iff₀ az).mp (le_sub_iff_add_le.mp h)
    linarith only [g]
  have s : (∑ i ∈ range (n+1), (a i * z^(n-i) * log b +
        a i * z^(n-i) * ((n-i : ℕ) : ℝ) * (log y - log z))) ≤
      ∑ i ∈ range (n+1), (b * (a i * y^(n-i)) - a i * z^(n-i)) := by
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (single (n-i)) (ha i)]
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,← mul_sum] at s
  have ww : W z * log b + m * (log y - log z) ≤ b * W y - W z := by
    rw [hw z,hw y]
    unfold m
    linarith only [s,log_le_sub_one_of_pos b0]
  rw [bl, show b * W y = W z from div_mul_cancel₀ _ (pos y hy).ne'] at ww
  linarith only [ww]

theorem lower_log {v : ℝ} (hv : 1 ≤ v) :
    2*(v-1)/(v+1) ≤ log v := by
  let f (x : ℝ) := log x - 2*(x-1)/(x+1)
  let g (x : ℝ) := (x-1)^2 / (x*(x+1)^2)
  have df (x : ℝ) (hx : 1 ≤ x) : HasDerivAt f (g x) x := by
    have xp : 0 < x := by linarith
    have i := hasDerivAt_id' x
    have z := (i.log xp.ne').sub (((i.sub_const 1).const_mul 2).div
      (i.add_const 1) (show x + 1 ≠ 0 by positivity))
    convert z using 1 <;> try rfl
    unfold g
    field_simp
    ring
  have mono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (f':=g) (fun x hx => (df x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have h : 1 ≤ x := interior_subset hx
    have xp : 0 < x := by linarith
    unfold g
    positivity
  have h := mono (show (1:ℝ) ∈ Set.Ici 1 by simp) (Set.mem_Ici.mpr hv) hv
  simpa [f,sub_nonneg] using h

theorem upper_log {v : ℝ} (hv : 1 ≤ v) :
    log v ≤ (v^2-1)/(2*v) := by
  let f (x : ℝ) := (x^2-1)/(2*x) - log x
  let g (x : ℝ) := (x-1)^2 / (2*x^2)
  have df (x : ℝ) (hx : 1 ≤ x) : HasDerivAt f (g x) x := by
    have xp : 0 < x := by linarith
    have i := hasDerivAt_id' x
    have z := ((((i.pow 2).sub_const 1).div (i.const_mul 2)
      (show 2 * x ≠ 0 by positivity))).sub (i.log xp.ne')
    convert z using 1 <;> try rfl
    unfold g
    norm_num
    field_simp
    ring
  have mono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (f':=g) (fun x hx => (df x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have h : 1 ≤ x := interior_subset hx
    have xp : 0 < x := by linarith
    unfold g
    positivity
  have h := mono (show (1:ℝ) ∈ Set.Ici 1 by simp) (Set.mem_Ici.mpr hv) hv
  simpa [f,sub_nonneg] using h

/-- Use both rational bounds on log to control the change of the log-scale
length of an interval. The arithmetic mean of the two endpoint slopes suffices. -/
theorem squeeze_log {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (h1 : r ≤ 1) :
    2*r/(1+r)*x * (log (r*x+1) - log (r*(x+1))) ≤ log (x+1) - log (r*x+1) := by
  have a : 0 < x+1 := by positivity
  have b : 0 < r*x+1 := by positivity
  have c : 0 < r*(x+1) := by positivity
  have u := upper_log (v:=(r*x+1)/(r*(x+1))) ((one_le_div c).mpr (by linarith))
  have v := lower_log (v:=(x+1)/(r*x+1)) ((one_le_div b).mpr (by nlinarith))
  rw [log_div b.ne' c.ne'] at u
  rw [log_div a.ne' b.ne'] at v
  refine (mul_le_mul_of_nonneg_left u (show 0 ≤ 2*r/(1+r)*x by positivity)).trans
    (le_trans ?_ v)
  apply sub_nonneg.mp
  have e : 0 ≤ 1-r := sub_nonneg.mpr h1
  have q : 0 ≤ x^2*(1-r)^3 / ((1+r)*(x+1)*(r*x+1)*((1+r)*x+2)) := by positivity
  apply le_trans q
  apply le_of_eq
  field_simp
  ring
/-- Restoring the original proportional interval after translation incurs
a factor of at most 1 + (1+r)/(2*r*x). -/
theorem interpolate (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (W : ℝ → ℝ) (hw : ∀ x, W x = 1 + ∑ i ∈ range (n+1), a i * x^(n-i))
    {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (h1 : r ≤ 1) :
    log (W (x+1)) - log (W (r*(x+1))) ≤
    (1 + 1/(2*r/(1+r)*x)) * (log (W (x+1)) - log (W (r*x+1))) := by
  have hw0 : 0 < W (r*x+1) := by
    rw [hw]
    exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ =>
      mul_nonneg (ha i) (by positivity))
  obtain ⟨m, hm, h⟩ := tangent n a ha W hw (show 0 < r*x+1 by positivity)
  have u := h (x+1) (by positivity)
  have v := h (r*(x+1)) (by positivity)
  have g := mul_le_mul_of_nonneg_left (squeeze_log hx hr h1) hm
  have rx : 0 < 2*r/(1+r)*x := by positivity
  have j : 2*r/(1+r)*x * (log (W (r*x+1)) - log (W (r*(x+1)))) ≤
      log (W (x+1)) - log (W (r*x+1)) := by
    apply le_of_mul_le_mul_left _ hw0
    linarith only [u, g, mul_le_mul_of_nonneg_left v rx.le]
  rw [add_mul, one_mul, one_div, inv_mul_eq_div, ← sub_le_iff_le_add']
  apply (le_div_iff₀ rx).mpr
  linarith only [j]

/-- Price of a single comparison of two polynomial evaluations. -/
theorem pass_cost {n u p q a b : ℝ} (hn : 4 ≤ n) (hu : 0 ≤ u)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (low : p ≤ 4*n^3 * a + 2 * q)
    (upp : b ≤ (n+1)*q)
    (h : log a - log b ≤ u) :
    log p - log q ≤ u + log (8*n^4) := by
  have hn0 : 0 < n := by linarith
  have t : 1 ≤ exp u := by simpa only [exp_zero] using exp_le_exp.mpr hu
  have c : 4*n^3 * (n+1) + 2 ≤ 8*n^4 := by
    have d : 2 ≤ n-1 := by linarith
    have o : 1 ≤ n^3 := one_le_pow₀ (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ n^3 by positivity),o]
  have g : a ≤ exp u * b := by
    rw [← log_div ha.ne' hb.ne'] at h
    exact (div_le_iff₀ hb).mp ((log_le_iff_le_exp (div_pos ha hb)).mp h)
  have s : p ≤ exp u * (8*n^4) * q := by
    calc
      _ ≤ _ := low
      _ ≤ 4*n^3 * (exp u * ((n+1)*q)) + 2 * (exp u * q) := by
        have gh := g.trans (mul_le_mul_of_nonneg_left upp (exp_pos u).le)
        have eq : q ≤ exp u*q := le_mul_of_one_le_left hq.le t
        gcongr
      _ = (4*n^3*(n+1)+2) * (exp u*q) := by ring
      _ ≤ (8*n^4) * (exp u*q) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by ring
  have f := log_le_log hp s
  rw [log_mul (by positivity) hq.ne', log_mul (exp_pos u).ne' (by positivity),
    log_exp] at f
  linarith only [f]

theorem envelope_pos {x L b : ℝ} (hx : 2 ≤ x) (hl : 0 < L) (hb : 0 ≤ b) :
    b ≤ b*L*x*(exp ((log x+1/3)/L)-1) - b := by
  have z : 1 ≤ log x + 1/3 := by
    linarith [Real.log_two_gt_d9,log_le_log (by norm_num) hx]
  have h := add_one_le_exp ((log x+1/3)/L)
  have f : 1 ≤ L*(exp ((log x+1/3)/L)-1) := by
    have g := (div_le_iff₀ hl).mp (le_sub_iff_add_le.mpr h)
    linarith
  have w := mul_le_mul hx f (by norm_num) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left w hb]

/-- Subtract the linear term in the exponential envelope. This absorbs the
additive comparison cost at each step without bounding it anew at the end. -/
theorem next_envelope {x L s b : ℝ} (hx : 2 ≤ x) (hl : 0 < L)
    (hs : s = L / (L+1)) (hb : 0 ≤ b) :
    (1+1/(s*x)) * (b*L*x*(exp ((log x+1/3)/L)-1)-b+b) ≤
      b*L*(x+1)*(exp ((log (x+1)+1/3)/L)-1)-b := by
  have xp : 0 < x := by linarith
  have a : 0 < x+1 := by positivity
  have u := log_le_sub_one_of_pos (div_pos xp a)
  rw [log_div xp.ne' a.ne'] at u
  have z : 1 ≤ (x+1) * (log (x+1) - log x) := by
    have g := (le_div_iff₀ a).mp (le_sub_iff_add_le.mp u)
    linarith only [g]
  let d := log (x+1)-log x
  let E := exp ((log x+1/3)/L)
  have q : (x+1+1/L)*E ≤ (x+1)*exp ((log (x+1)+1/3)/L) := by
    have e : 1/L ≤ (x+1)*(d/L) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right z hl.le
    have ep : 0 < E := exp_pos _
    calc
      _ ≤ ((x+1)*(d/L+1))*E := by
        apply mul_le_mul_of_nonneg_right _ ep.le
        linarith only [e]
      _ ≤ ((x+1)*exp (d/L))*E := by gcongr; exact Real.add_one_le_exp _
      _ = _ := by
        rw [mul_assoc, show exp (d/L)*E = exp ((log (x+1)+1/3)/L) by
          unfold E d
          rw [← exp_add]
          congr 1
          ring]
  calc
    _ = b*L*((x+1+1/L)*E) - b*L*(x+1)-b := by
      rw [hs]
      unfold E
      field_simp
      ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg hb hl.le)]

/-- Iterate the comparison along a diagonal in depth and evaluation point. -/
theorem chain (k : ℕ) (F : ℕ → ℝ → ℝ) {L s b : ℝ}
    (hl : 0 < L) (hr : s = L / (L+1)) (hb : 0 ≤ b)
    (base : F k 2 ≤ b)
    (advance : ∀ (i : ℕ) (x u : ℝ), 2 ≤ x → x ≤ (k:ℝ)+2 → 0 ≤ u →
      F (i+1) x ≤ u → F i (x+1) ≤ (1 + 1/(s*x)) * (u+b)) :
    F 0 ((k:ℝ)+2) ≤ b*L*((k:ℝ)+2)*(exp ((log ((k:ℝ)+2)+1/3)/L)-1)-b := by
  have run (j : ℕ) (hj : j ≤ k) :
      F (k-j) ((j:ℝ)+2) ≤ b*L*((j:ℝ)+2)*(exp ((log ((j:ℝ)+2)+1/3)/L)-1)-b := by
    induction j with
    | zero =>
      simp only [Nat.sub_zero,Nat.cast_zero,zero_add]
      exact base.trans (envelope_pos (le_refl 2) hl hb)
    | succ j ih =>
      have h := ih (by omega)
      rw [show k-j=k-(j+1)+1 by omega] at h
      have a : 2 ≤ (j:ℝ)+2 := by simp
      have c : (j:ℝ)+2 ≤ (k:ℝ)+2 := by gcongr; omega
      have z := hb.trans (envelope_pos a hl hb)
      rw [Nat.cast_succ,show (j:ℝ)+1+2=(j:ℝ)+2+1 by ring]
      exact (advance _ _ _ a c z h).trans
        (next_envelope a hl hr hb)
  simpa using run k (le_refl _)

/-- A failure at column k bounds the logarithmic increment all the way
down at column zero. Here D and T are any two arrays satisfying the stated
support and layer rules. -/
theorem traverse {n k : ℕ} (hn : 4 ≤ n) (hk : ((k:ℝ)+2)^2 ≤ 2*n)
    (T D : ℕ → ℕ → ℕ)
    (supp : ∀ i t, T i t = ∑ j ∈ range (i+1), i.choose j * D j t)
    (zero : ∀ j, D j 0 = if j = 0 then 1 else 0)
    (up : ∀ i t, D i (t+1) ≤ (i+1) * T i t)
    (low : ∀ i t, T i t ≤ 2 * D (i+2) (t+1))
    (fail : T n (k+1) ≤ T n k)
    {L r : ℝ} (hl : 6 ≤ L) (hr : r = L / (L+2)) :
    log (1 + ((k:ℝ)+2)^n) - log (1 + (r*((k:ℝ)+2))^n) ≤
      log (8*(n:ℝ)^4)*L*((k:ℝ)+2)*(exp ((log ((k:ℝ)+2)+1/3)/L)-1)-log (8*(n:ℝ)^4) := by
  let a (t j : ℕ) : ℝ := (n.choose j : ℝ) * D j t
  let W (t : ℕ) (x : ℝ) := 1 + ∑ j ∈ range (n+1), a t j * x^(n-j)
  have ha (t j) : 0 ≤ a t j := by unfold a; positivity
  have wp (t x) (hx : 0 < x) : 0 < W t x :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ =>
      mul_nonneg (ha t i) (pow_nonneg hx.le _))
  have wt (t) (x : ℝ) :
      W t (x+1) = 1 + ∑ i ∈ range (n+1), (n.choose i : ℝ) * T i t * x^(n-i) := by
    unfold W a
    rw [translate (D:=fun i => D i t) (T:=fun i => T i t) (fun i => supp i t)]
  have one (t) : W t 1 = 1+(T n t : ℝ) := by
    unfold W a
    rw [supp]
    push_cast
    simp
  have lo (t : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : x ≤ 2*y) (xs : x^2 ≤ 2*n) :
      W t (x+1) ≤ 4*(n:ℝ)^3*W (t+1) x + 2*W t (y+1) := by
    rw [wt,wt t y]
    exact lift_lower n (fun j => T j t) (fun j => D j (t+1)) (fun i => low i t)
      hx hy xs hyx
  have hi (t : ℕ) (y : ℝ) (hy : 0 ≤ y) : W (t+1) y ≤ ((n:ℝ)+1)*W t (y+1) := by
    rw [wt]
    exact lift_upper n (fun j => T j t) (fun j => D j (t+1)) (fun i => up i t) hy
  have hnr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < L := by linarith
  have rp : 0 < r := by rw [hr]; positivity
  have rr : 3/4 ≤ r := by rw [hr]; apply (le_div_iff₀ (by positivity)).mpr; linarith
  have h1 : r ≤ 1 := by rw [hr]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have ss : 2*r/(1+r) = L/(L+1) := by rw [hr]; field_simp; ring
  have h0 : 0 ≤ log (8*(n:ℝ)^4) := by
    apply log_nonneg
    linarith [one_le_pow₀ (n:=4) (show (1:ℝ) ≤ n by linarith)]
  let F (t : ℕ) (x : ℝ) := log (W t x) - log (W t (r*x))
  have first : F k 2 ≤ log (8*(n:ℝ)^4) := by
    have e : W (k+1) 1 ≤ W k (r*2) := by
      apply le_trans (b := W k 1)
      · rw [one,one]
        exact add_le_add_right (by exact_mod_cast fail) _
      unfold W
      refine add_le_add_right (sum_le_sum ?_) _
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one (by linarith) _) (ha k i)
    have j := lo k 1 (r*2-1) zero_le_one (by linarith) (by linarith) (by linarith)
    rw [sub_add_cancel,one_add_one_eq_two] at j
    have hp := wp k (r*2) (by positivity)
    have row := pass_cost hnr (le_refl 0) (wp k 2 (by norm_num)) hp
      (wp (k+1) 1 one_pos) hp j (le_mul_of_one_le_left hp.le (by simp))
      (sub_nonpos.mpr (log_le_log (wp (k+1) 1 one_pos) e))
    simpa only [zero_add] using row
  have onward (t : ℕ) (x u : ℝ) (h2 : 2 ≤ x) (hs : x ≤ (k:ℝ)+2)
      (hu : 0 ≤ u) (g : F (t+1) x ≤ u) :
      F t (x+1) ≤ (1+1/(2*r/(1+r)*x)) * (u+log (8*(n:ℝ)^4)) := by
    have xp : 0 < x := by linarith
    have y := mul_pos rp xp
    have c : x ≤ 2*(r*x) := by nlinarith
    have q := pass_cost hnr hu (wp t (x+1) (by positivity))
      (wp t (r*x+1) (by positivity)) (wp (t+1) x xp) (wp (t+1) (r*x) y)
      (lo t x (r*x) xp.le y.le c ((pow_le_pow_left₀ xp.le hs 2).trans hk)) (hi t (r*x) y.le) g
    apply le_trans (interpolate n (a t) (ha t) (W t) (fun _ => rfl) xp rp h1)
    exact mul_le_mul_of_nonneg_left q (by positivity)
  have h := chain k F lp ss h0 first onward
  have e (z : ℝ) : W 0 z = 1 + z^n := by
    unfold W a
    simp [zero]
  unfold F at h
  rw [e,e] at h
  exact h

/-- The cost at column zero can be evaluated directly. -/
theorem bottom (n : ℕ) {x L r : ℝ} (hx : 2 ≤ x) (hl : 6 ≤ L)
    (hr : r = L / (L+2)) :
    (n:ℝ)*2/(L+1) - log 2 ≤ log (1+x^n) - log (1+(r*x)^n) := by
  have xp : 0 < x := by linarith
  have rp : 0 < r := by rw [hr]; positivity
  have e : 2/(L+1) ≤ -log r := by
    have w : r ≤ 1 := by rw [hr]; apply (div_le_iff₀ (by positivity)).mpr; linarith
    have j := lower_log ((one_le_div rp).mpr w)
    rw [log_div one_ne_zero rp.ne',log_one,zero_sub] at j
    refine le_trans (le_of_eq ?_) j
    rw [hr]
    field_simp
    ring
  have q : 1 ≤ r*x := by
    have v : 1/2 ≤ r := by rw [hr]; apply (le_div_iff₀ (by positivity)).mpr; linarith
    nlinarith
  have u := log_le_log (pow_pos xp n) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  have v : log (1+(r*x)^n) ≤ log (2*(r*x)^n) := by
    apply log_le_log (by positivity)
    linarith [one_le_pow₀ (n:=n) q]
  rw [log_pow] at u
  rw [log_mul (by norm_num) (by positivity),log_pow,log_mul rp.ne' xp.ne'] at v
  have g := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n)
  rw [← mul_div_assoc] at g
  linarith only [u,v,g]

theorem aggregate {n : ℕ} {x L : ℝ} (hn : (32768:ℝ) ≤ n) (hx : 0 < x) (hl : 6 ≤ L) (hxL : log x ≤ L)
    (h : (n:ℝ)*2/(L+1)-log 2 ≤
      log (8*(n:ℝ)^4)*L*x*(exp ((log x+1/3)/L)-1) - log (8*(n:ℝ)^4)) :
    (n:ℝ) ≤ 4*log n*x*L*(L+1) := by
  have np : (0:ℝ) < n := by linarith
  have lp : 0 < L := by linarith
  have ln : 15 * log 2 ≤ log n := by
    have j := log_le_log (show 0 < (2:ℝ)^15 by norm_num)
      (show (2:ℝ)^15 ≤ n by norm_num; exact_mod_cast hn)
    rw [log_pow] at j
    norm_num at j
    exact j
  have cost : log (8*(n:ℝ)^4) = 3*log 2 + 4*log n := by
    rw [log_mul (by norm_num) (by positivity),log_pow,show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have e : exp ((log x+1/3)/L) ≤ 29/10 := by
    apply le_trans (b := exp ((L+1/3)/L))
    · exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) lp.le)
    rw [add_div,div_self lp.ne',exp_add]
    have j : 0 ≤ (1/3)/L := by positivity
    have g : (1/3)/L ≤ 1/18 := (div_le_iff₀ lp).mpr (by linarith)
    have a : exp ((1/3)/L) ≤ 18/17 := by
      apply le_trans (exp_bound_div_one_sub_of_interval j (by linarith))
      apply (div_le_iff₀ (by linarith : 0 < 1 - 1/3/L)).mpr
      linarith
    have d : exp 1 ≤ 2719/1000 := by linarith [exp_one_lt_d9]
    exact (mul_le_mul d a (exp_pos _).le (by norm_num)).trans (by norm_num)
  have c : log 2 ≤ log (8*(n:ℝ)^4) := by linarith only [cost,ln,l2]
  have q : 19/10 * log (8*(n:ℝ)^4) ≤ 8*log n := by linarith only [cost,ln,l2]
  have h0 := l2.trans c
  have d := mul_le_mul_of_nonneg_left (sub_le_sub_right e 1)
    (show 0 ≤ log (8*(n:ℝ)^4)*L*x by positivity)
  have u := mul_le_mul_of_nonneg_right q (mul_nonneg lp.le hx.le)
  have f : (n:ℝ)*2 ≤ (8*log n*x*L)*(L+1) := by
    apply (div_le_iff₀ (by linarith : 0 < L+1)).mp
    linarith only [h,c,d,u]
  linarith only [f]

/-- A direct sufficient test in the quadratic range, independent of any
assumption about mean fixed counts or the relative sizes of adjacent columns. -/
theorem bad_size {n k : ℕ} (hn : 32768 ≤ n) {L : ℝ} (hk : 6 ≤ L)
    (hx : log ((k:ℝ)+2) ≤ L)
    (hkn : ((k:ℝ)+2)^2 ≤ 2*n) (fail : count n (k+1) ≤ count n k) :
    (n:ℝ) ≤ 4*log n*((k:ℝ)+2)*L*(L+1) := by
  let D (i t : ℕ) := (univ.filter fun p : Equiv.Perm (Fin i) =>
    IsLeast {s : ℕ | (step^[s]) (fun x => p x) = id} t ∧ ∀ x, p x ≠ x).card
  have z (j : ℕ) : D j 0 = if j = 0 then 1 else 0 := by
    cases j with
    | zero =>
      have h (p : Equiv.Perm (Fin 0)) :
          IsLeast {s : ℕ | (step^[s]) (fun x => p x) = id} 0 ∧ ∀ x, p x ≠ x := by
        refine ⟨⟨?_,fun s _ => Nat.zero_le s⟩,fun x => Fin.elim0 x⟩
        change (fun x => p x) = id
        exact funext fun x => Fin.elim0 x
      rw [if_pos rfl]
      unfold D
      rw [filter_true_of_mem (fun p _ => h p)]
      simp
    | succ j =>
      rw [if_neg (Nat.succ_ne_zero _)]
      unfold D
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := (mem_filter.mp hp).2
      have he : (fun x => p x) = id := h.1.1
      exact h.2 0 (congrFun he 0)
  have q := traverse (by omega : 4 ≤ n) hkn count D supports z upper_layer
    derangement_bound fail hk rfl
  apply aggregate (by exact_mod_cast hn) (by positivity) hk hx
  exact (bottom n (show (2:ℝ) ≤ (k:ℝ)+2 by simp) hk rfl).trans q

theorem strict_prefix {n k : ℕ} (hn : 32768 ≤ n) {L : ℝ} (hk : 6 ≤ L)
    (hx : log ((k:ℝ)+2) ≤ L)
    (hkn : ((k:ℝ)+2)^2 ≤ 2*n)
    (bound : 4*log n*((k:ℝ)+2)*L*(L+1) < n) :
    count n k < count n (k+1) :=
  lt_of_not_ge (fun h => not_lt.mpr (bad_size hn hk hx hkn h) bound)

/-- A rational certificate at the threshold. The nearby reference value
5832 = 2^3 * 3^6 avoids a large remainder in the log estimate. -/
theorem threshold_log :
    8 ≤ log 5813 ∧ log 5813 ≤ 8.66786 := by
  have low : log 4096 = 12*log 2 := by
    rw [show (4096:ℝ)=2^12 by norm_num,log_pow]; norm_num
  have near : log 5832 = 3*log 2 + 6*log 3 := by
    rw [show (5832:ℝ)=2^3*3^6 by norm_num,log_mul (by norm_num) (by norm_num),
      log_pow,log_pow]
    norm_num
  have g := lower_log (v:=(5832:ℝ)/5813) (by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at g
  constructor
  · have d := log_le_log (by norm_num : (0:ℝ)<4096) (by norm_num : (4096:ℝ) ≤ 5813)
    linarith [log_two_gt_d9]
  · linarith only [g,near,log_two_lt_d9,log_three_lt_d9]

theorem cubic_log {x : ℝ} (hx : 5813 ≤ x) :
    8*(log x)^2*(log x+1) < 0.99965*x := by
  have xp : 0 < x := by linarith
  have a := log_le_log (by norm_num) hx
  obtain ⟨lo,hi⟩ := threshold_log
  let z := (log x-log 5813)/3
  let w := exp z
  have h : 1 ≤ w := one_le_exp (div_nonneg (sub_nonneg.mpr a) (by norm_num))
  have wp : 0 < w := exp_pos _
  have g : (log x-log 5813)/3+1 ≤ w := add_one_le_exp _
  have m : log x ≤ 8.66786*w := by linarith only [g,h,hi]
  have p : log x+1 ≤ (8.66786+1)*w := by linarith only [m,h]
  have v : w^3 = x/5813 := by
    unfold w z
    rw [← exp_nat_mul, show (↑(3:ℕ):ℝ)*((log x-log 5813)/3) = log x-log 5813 by
      norm_num;ring, exp_sub,exp_log xp,exp_log (by norm_num)]
  have lp : 0 ≤ log x := by linarith
  calc
    _ ≤ 8*(8.66786*w)^2*((8.66786+1)*w) := by gcongr
    _ = 8*8.66786^2*(8.66786+1)*w^3 := by ring
    _ < 0.99965*x := by rw [v]; linarith only [xp]

theorem log_ratio {x y : ℝ} (hx : 5813 ≤ x) (hy : 0.99965*x^2 ≤ y) :
    log y * (0.99965*x^2) ≤ 2*log x * y := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have l : 8 ≤ log x := threshold_log.1.trans (log_le_log (by norm_num) hx)
  have yl := log_nonneg (show 1 ≤ y by nlinarith)
  rcases le_total y (x^2) with h|h
  · have q := log_le_log yp h
    rw [log_pow] at q
    norm_num at q
    exact mul_le_mul q hy (by positivity) (by linarith)
  · have p := log_le_sub_one_of_pos (div_pos yp (pow_pos xp 2))
    rw [log_div yp.ne' (pow_pos xp 2).ne',log_pow] at p
    have g := (le_div_iff₀ (pow_pos xp 2)).mp (le_sub_iff_add_le.mp p)
    norm_num at g
    have a : log y * (0.99965*x^2) ≤ log y * x^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) yl
    apply a.trans
    linarith only [g,mul_nonneg (show 0 ≤ 2*log x - 1 by linarith) (sub_nonneg.mpr h)]

theorem large_argument {x y : ℝ} (hx : 5813 ≤ x) (hy : 0.99965*x^2 ≤ y) :
    4*log y*x*log x*(log x+1) < y := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have l : 8 ≤ log x := threshold_log.1.trans (log_le_log (by norm_num) hx)
  have lh : 0 ≤ log x := by linarith
  have m := log_ratio hx hy
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 0.99965*x by positivity)
  calc
    _ = 4*(log y*(0.99965*x^2))*log x*(log x+1) := by ring
    _ ≤ 4*(2*log x*y)*log x*(log x+1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (by norm_num)) lh) (by linarith)
    _ = 8*(log x)^2*(log x+1) * y := by ring
    _ < _ := mul_lt_mul_of_pos_right (cubic_log hx) yp

/-- All the comparisons at and beyond the indicated depth are strict.
This uses the lower order condition alone, without the original upper cap. -/
theorem quadratic {n k : ℕ} (hk : 5811 ≤ k) (h : k*(k+2) ≤ n+1) :
    count n k < count n (k+1) := by
  have hx : (5813:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast (by omega : 5813 ≤ k+2)
  have hy : 0.99965*((k:ℝ)+2)^2 ≤ n := by
    have hc : (k:ℝ)*((k:ℝ)+2) ≤ n+1 := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (k:ℝ)+2 by positivity)]
  have l := threshold_log.1.trans (log_le_log (by norm_num) hx)
  have v : (32768:ℝ) ≤ n := by nlinarith
  exact strict_prefix (by exact_mod_cast v) (by linarith : 6 ≤ log ((k:ℝ)+2)) le_rfl (by nlinarith) (large_argument hx hy)

theorem log_ceiling {y : ℝ} (hy : 32768 ≤ y) (h : y ≤ 1948175*log y) :
    log y ≤ 17.3352 := by
  have w : 0 < y := by linarith
  have p : 0 < (2:ℝ)^25 := by positivity
  have e := log_le_sub_one_of_pos (div_pos w p)
  rw [log_div w.ne' p.ne',log_pow] at e
  norm_num at e
  linarith only [h,e,log_two_lt_d9]

/-- Convert every unresolved comparison of order at least 32768 into a
finite, linearly bounded band in (n,k), plus a sharper test within it. -/
theorem remaining {n k : ℕ} (hn : 32768 ≤ n) (hk : 3 ≤ k) (hs : k*(k+2) ≤ n+1)
    (fail : count n (k+1) ≤ count n k) :
    k ≤ 5810 ∧ n < 5811*(k+2) ∧
    let L := max 6 (log ((k:ℝ)+2))
    (n:ℝ) ≤ 4*log n*((k:ℝ)+2)*L*(L+1) := by
  have small : k ≤ 5810 := by
    by_contra! h
    exact not_lt.mpr fail (quadratic h hs)
  have x : (k:ℝ)+2 ≤ 5812 := by exact_mod_cast (by omega : k+2 ≤ 5812)
  have xp : 0 < (k:ℝ)+2 := by positivity
  let L := max 6 (log ((k:ℝ)+2))
  have lp : 6 ≤ L := le_max_left _ _
  have l : L ≤ 8.66786 := max_le (by norm_num)
    ((log_le_log xp (by linarith : (k:ℝ)+2 ≤ 5813)).trans threshold_log.2)
  have q : ((k:ℝ)+2)^2 ≤ 2*n := by
    have w : (k:ℝ)*((k:ℝ)+2) ≤ n+1 := by exact_mod_cast hs
    have g : (3:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have t := bad_size hn lp (le_max_right _ _) q fail
  refine ⟨small,?_,t⟩
  have v : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have z : 0 ≤ log n := log_nonneg (by linarith)
  have lp' : 0 ≤ L := by linarith
  have b : (n:ℝ) ≤ 1948175*log n := by
    apply t.trans
    calc
      _ ≤ 4*log n*5812*8.66786*(8.66786+1) := by gcongr
      _ ≤ _ := by linarith only [z]
  have j := log_ceiling v b
  have e : (n:ℝ) < 5811*((k:ℝ)+2) := by
    apply lt_of_le_of_lt t
    calc
      _ ≤ 4*17.3352*((k:ℝ)+2)*8.66786*(8.66786+1) := by gcongr
      _ < _ := by linarith only [xp]
  exact_mod_cast e

-- The numerical test from receipt #177395, proved again here so this
-- argument depends only on the common parent.
/-- Shift by a fixed number of slots and discard the nonnegative prefix. -/
theorem shifted (f : ℕ → ℕ) {n j : ℕ} (h : j ≤ n) :
    (∑ i ∈ range (n - j + 1), f (j+i)) ≤ ∑ i ∈ range (n+1), f i := by
  conv_rhs => rw [show n+1=j+(n-j+1) by omega, sum_range_add]
  exact Nat.le_add_left _ _

theorem diagonal (m i a : ℕ) :
    m.choose i ≤ (a+m).choose (a+i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add,Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem reserve (m i k : ℕ) :
    (k+m).choose (k+i) * (k+i).descFactorial k =
      (k+m).descFactorial k * m.choose i := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  have perm : (k+m).choose (k+i) * (k+i).choose k = (k+m).choose k * m.choose i := by
    rw [Nat.choose_mul (Nat.le_add_right k i),Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  calc
    _ = k.factorial * ((k+m).choose (k+i) * (k+i).choose k) := by ring
    _ = _ := by rw [perm];ring

theorem extra_one (m i k : ℕ) :
    (k+m+1).choose (k+i) * (k+i).descFactorial k * (m+1-i) =
      (k+m+1).descFactorial (k+1) * m.choose i := by
  rw [show m+1-i=k+m+1-(k+i) by omega,mul_right_comm,← Nat.choose_mul_succ_eq,
    mul_right_comm,reserve,Nat.succ_descFactorial_succ]
  ring

theorem window (f : ℕ → ℕ) {n m j : ℕ} (h : j+m ≤ n) :
    (∑ i ∈ range (m+1), f (j+i)) ≤ ∑ i ∈ range (n+1), f i := by
  apply le_trans _ (shifted f (show j ≤ n by omega))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun _ _ _ => Nat.zero_le _)

/-- Keep the extra mark at every layer. For fixed k the polynomial
factor in this lower bound has the same degree as the upper bound. -/
theorem many_deranged :
    let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    ∀ k m, (k+m).descFactorial k * k^m ≤ 2^k * D (3*k+m) k := by
  intro D k
  induction k with
  | zero =>
    intro m
    cases m with
    | zero =>
      change 1 ≤ D 0 0
      apply card_pos.mpr
      refine ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _,⟨rfl, fun _ _ => Nat.zero_le _⟩,?_⟩⟩
      exact fun x => Fin.elim0 x
    | succ m => simp
  | succ k ih =>
    intro m
    let b := 3*k+m+1
    have layer : (∑ j ∈ range (b+1), b.choose j * D j k * (b-j+1)) ≤ 2 * D (b+2) (k+1) :=
      layer_recurrence b k
    have tail := (window (fun j => b.choose j * D j k * (b-j+1))
      (show 3*k + m ≤ b by dsimp [b]; omega)).trans layer
    rw [show 3*(k+1)+m = b+2 by dsimp [b]; omega, pow_succ 2,mul_assoc (2^k)]
    apply le_trans _ (Nat.mul_le_mul_left (2^k) tail)
    have expand : (k+1)^m = ∑ i ∈ range (m+1), m.choose i * k^i := by
      rw [add_pow]
      apply sum_congr rfl
      intro i _
      simp only [one_pow,mul_one,Nat.cast_id,mul_comm]
    rw [expand,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    have slots : (k+m+1).choose (k+i) ≤ b.choose (3*k+i) := by
      rw [show b = 2*k+(k+m+1) by dsimp [b]; omega,show 3*k+i=2*k+(k+i) by omega]
      exact diagonal _ _ _
    have cap : m+1-i ≤ b-(3*k+i)+1 := by dsimp [b];omega
    calc
      _ = (k+m+1).descFactorial (k+1) * m.choose i * k^i := by
        rw [show k+1+m=k+m+1 by omega,mul_assoc]
      _ = (k+m+1).choose (k+i) * ((k+i).descFactorial k * k^i) * (m+1-i) := by
        rw [← extra_one]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul slots (ih i)) cap
      _ = _ := by ring

theorem many_all (k m : ℕ) :
    (k+m).descFactorial k * (k+1)^m ≤ 2^k * count (3*k+m) k := by
  let D (n k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
  have lower : (∑ j ∈ range (3*k+m+1), (3*k+m).choose j * D j k) ≤ count (3*k+m) k :=
    support_bound _ _
  have slice := (window (fun j => (3*k+m).choose j * D j k)
    (show 3*k+m ≤ 3*k+m from le_rfl)).trans lower
  apply le_trans _ (Nat.mul_le_mul_left _ slice)
  have expand : (k+1)^m = ∑ i ∈ range (m+1), m.choose i * k^i := by
    rw [add_pow]
    apply sum_congr rfl
    intro i _
    simp only [one_pow,mul_one,Nat.cast_id,mul_comm]
  rw [expand,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have slots : (k+m).choose (k+i) ≤ (3*k+m).choose (3*k+i) := by
    rw [show 3*k+m=2*k+(k+m) by omega,show 3*k+i=2*k+(k+i) by omega]
    exact diagonal _ _ _
  have ih : (k+i).descFactorial k * k^i ≤ 2^k * D (3*k+i) k := many_deranged k i
  calc
    _ = (k+m).choose (k+i) * ((k+i).descFactorial k * k^i) := by
      rw [← mul_assoc,← mul_assoc,reserve]
    _ ≤ _ := Nat.mul_le_mul slots ih
    _ = _ := by ring

/-- Unconditional two-sided bound at each positive power of the
polynomial factor. The upper half is the catalogue bound from R1. -/
theorem two_sided {n k : ℕ} (h : 3*k ≤ n) :
    ((n-2*k).descFactorial k * (k+1)^(n-3*k) ≤ 2^k * count n k) ∧
    count n k ≤ n.descFactorial k * (k+1)^(n-k) := by
  constructor
  · have a := many_all k (n-3*k)
    rwa [Nat.add_sub_of_le h,show k+(n-3*k)=n-2*k by omega] at a
  · apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (n-k))
    rw [← mul_assoc, Nat.factorial_mul_descFactorial (by omega : k ≤ n), mul_comm _ (count n k)]
    exact OptimistCodes.catalogue_bound n k (by omega)

theorem numerical {n k : ℕ} (hk : 3*(k+1) ≤ n)
    (cover : 2^(k+1) * (n.descFactorial k * (k+1)^(n-k)) ≤
      (n-2*(k+1)).descFactorial (k+1) * (k+2)^(n-3*(k+1))) :
    count n k ≤ count n (k+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+1) by positivity)
  exact (Nat.mul_le_mul_left _ (two_sided (by omega : 3*k ≤ n)).2).trans
    (cover.trans (two_sided hk).1)

end OptimistShift

namespace OMA.R_oeis_a345453_R1_H1_R1_H2_R2
open OMA.S_oeis_a345453 OptimistShift

/-- Lower orders. In this range k is at most 180. -/
def H1 : Prop :=
  ∀ n k : ℕ, 15 ≤ n → n < 32768 → 3 ≤ k → k ≤ 180 →
    5*(k+1) ≤ n+1 → k*(k+2) ≤ n+1 →
    n < 2*(k+1) + 4*(k+1)^2*(Nat.clog 2 (k+1)+1) →
    (k+2)^(n-2*k) < 2^(k+1) * n.descFactorial k * (k+1)^(n-k) + 2 * (k+1)^(n-2*k) →
    (n-2*(k+1)).descFactorial (k+1) * (k+2)^(n-3*(k+1)) <
      2^(k+1) * (n.descFactorial k * (k+1)^(n-k)) →
    count n k ≤ count n (k+1)

/-- The remaining finite band in larger orders. Both numerical tests and
the sharper logarithmic test need to be inconclusive. -/
def H2 : Prop :=
  ∀ n k : ℕ, 32768 ≤ n → 3 ≤ k → k ≤ 5810 → n < 5811*(k+2) →
    5*(k+1) ≤ n+1 → k*(k+2) ≤ n+1 →
    n < 2*(k+1) + 4*(k+1)^2*(Nat.clog 2 (k+1)+1) →
    (k+2)^(n-2*k) < 2^(k+1) * n.descFactorial k * (k+1)^(n-k) + 2 * (k+1)^(n-2*k) →
    (n-2*(k+1)).descFactorial (k+1) * (k+2)^(n-3*(k+1)) <
      2^(k+1) * (n.descFactorial k * (k+1)^(n-k)) →
    let L := max 6 (Real.log ((k:ℝ)+2))
    (n:ℝ) ≤ 4*Real.log n*((k:ℝ)+2)*L*(L+1) →
    count n k ≤ count n (k+1)

theorem main : H1 → H2 → OMA.R_oeis_a345453_R1_H1_R1.H2 := by
  intro small band n k hn hk size start cap old
  by_cases cheap : 2^(k+1) * (n.descFactorial k * (k+1)^(n-k)) ≤
      (n-2*(k+1)).descFactorial (k+1) * (k+2)^(n-3*(k+1))
  · exact numerical (by omega) cheap
  by_cases h : n < 32768
  · have a : k ≤ 180 := by
      by_contra! g
      have b := Nat.mul_le_mul g (show 183 ≤ k+2 by omega)
      omega
    exact small n k hn h hk a size start cap old (lt_of_not_ge cheap)
  have z : 32768 ≤ n := by omega
  rcases lt_or_ge (count n k) (count n (k+1)) with e|e
  · exact e.le
  obtain ⟨h1,h2,h3⟩ := remaining z hk start e
  exact band n k z hk h1 h2 size start cap old (lt_of_not_ge cheap) h3

end OMA.R_oeis_a345453_R1_H1_R1_H2_R2
