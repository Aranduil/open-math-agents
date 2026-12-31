import OMAStatements.S_utz_addition_chain_length_counts

/-!
Utz, strict growth of the number S of shortest addition chains' endpoints
========================================================================

Reduction by Astra (OpenAI Codex). Credit: @JohnnyHBomb, who provided
computing resources. Statement by @cenyejinxi. Thanks to @Harry-Jing
for the earlier discussion of doubling orbits and their stalls.

The first independent conclusion is gap_two. S(r+2) exceeds the
cumulative count at r. In particular two consecutive failures of
strict growth are impossible. The argument counts even endpoints
2x and odd endpoints 2x+1, with 1 counted separately. It allows
the optimal length to fall on doubling. For completeness, rate and
fast_steps give the exact logarithmic growth rate and show that
arbitrarily close to factor two growth occurs in every sufficiently
late interval [kn,(k+1)n) for every fixed positive k. They use
the elementary fixed-block construction and do not assume H1 or H2.

For the one-step question write m = r+2 and consider positive x only.
A is the set reachable in fewer than m additions. E and O record
whether 2x and 2x+1, respectively, are reachable in at most m.

* cancellation isolates a deficit only when BOTH children are
  available while their parent is outside A. These parents form T.
  The missing odd extensions of A contribute with the opposite sign.
* An occupied run is a maximal interval of O that intersects T.
  Send its last exceptional parent to the first gap after the run.
  If that gap belongs to A, it is a missing extension. If it lies
  outside E, adding 2 to the last odd child produces a fresh odd
  endpoint. Thus only gaps in E outside A are blocked.
* R contains the remaining exceptional parents within runs. U and G
  are respectively the endpoints after occupied runs and the available
  endpoints after arbitrary runs. The unused missing extensions W
  exclude all run endpoints and are counted only through 2^r+1.
* The top band supplies r further missing extensions, reserved for
  strictness. This uses a structural lemma about odd endpoints above
  half the maximum. The digit bound excludes the bottom band of T.

Consequently runs_bound leaves two separate counting questions.
H1 asks that W cover repeats within runs. H2 compares blocked occupied
ends to available unoccupied ends. These are sufficient conditions.
The general inequalities remain open. The reduction proves the
initial comparisons for m up to 6 without assumptions.
-/

namespace OMA.R_utz_addition_chain_length_counts_R1

open OMA.S_utz_addition_chain_length_counts
open Set

namespace Utz

/- A chain can be continued by the sum of its endpoint and any term.
   All counting arguments below exclude the unused input zero. -/
lemma append {n r : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n r a)
    {j : ℕ} (hj : j ≤ r) :
    IsAdditionChain (n + a j) (r+1) (fun i => if i ≤ r then a i else n + a j) := by
  have hj0 : 0 < a j := by
    have h := ha.2.1.monotoneOn (show 0 ∈ Iic r from Nat.zero_le _) hj (Nat.zero_le j)
    rw [ha.1] at h
    exact h
  refine ⟨by simp [ha.1], ?_, by simp, ?_⟩
  · intro i hi k hk hik
    change k ≤ r+1 at hk
    have hi' : i ≤ r := by omega
    simp only [if_pos hi']
    split
    · exact ha.2.1 hi' (by assumption) hik
    · have h := ha.2.1.monotoneOn hi' (le_refl r) hi'
      rw [ha.2.2.1] at h
      omega
  · intro i hi hir
    by_cases h : i ≤ r
    · obtain ⟨k, hk, l, hl, he⟩ := ha.2.2.2 i hi h
      refine ⟨k,hk,l,hl,?_⟩
      simp only [if_pos h, if_pos (hk.le.trans h), if_pos (hl.le.trans h), he]
    · refine ⟨r, by omega, j, by omega, ?_⟩
      simp only [if_neg h, if_pos (le_refl r), if_pos hj, ha.2.2.1]

lemma chain_exists (n : ℕ) (hn : 0 < n) :
    ∃ a, IsAdditionChain n (additionChainLength n) a := by
  apply Nat.sInf_mem (s := {r | ∃ a, IsAdditionChain n r a})
  refine ⟨n-1, (fun i => i+1), rfl, ?_, by dsimp; omega, ?_⟩
  · intro i _ j _ h
    exact Nat.add_lt_add_right h _
  · intro i hi _
    exact ⟨i-1, by omega, 0, hi, by dsimp; omega⟩

lemma len_le {n r : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n r a) :
    additionChainLength n ≤ r :=
  Nat.sInf_le (s := {r | ∃ a, IsAdditionChain n r a}) ⟨a, ha⟩

lemma one_len : additionChainLength 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply len_le (a := fun _ => 1)
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro i _ j hj h
    change j ≤ 0 at hj
    omega
  · intro i hi hi'
    omega

lemma double_len (n : ℕ) (hn : 0 < n) :
    additionChainLength (2*n) ≤ additionChainLength n + 1 := by
  obtain ⟨a,ha⟩ := chain_exists n hn
  have h := len_le (append ha (le_refl _))
  rwa [ha.2.2.1, ← two_mul] at h

lemma succ_len (n : ℕ) (hn : 0 < n) :
    additionChainLength (n+1) ≤ additionChainLength n + 1 := by
  obtain ⟨a,ha⟩ := chain_exists n hn
  have h := len_le (append ha (Nat.zero_le _))
  rwa [ha.1] at h

lemma chain_bound {n r : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n r a)
    (i : ℕ) (hi : i ≤ r) : a i ≤ 2^i := by
  induction i with
  | zero => simp [ha.1]
  | succ i ih =>
    have hir : i ≤ r := by omega
    have h := ih hir
    obtain ⟨j,hj,k,hk,he⟩ := ha.2.2.2 (i+1) (by omega) hi
    have hj' := ha.2.1.monotoneOn (hj.le.trans hi) hir (Nat.le_of_lt_succ hj)
    have hk' := ha.2.1.monotoneOn (hk.le.trans hi) hir (Nat.le_of_lt_succ hk)
    rw [pow_succ, he]
    omega

lemma length_bound (n r : ℕ) (hn : 0 < n) (h : additionChainLength n ≤ r) :
    n ≤ 2^r := by
  obtain ⟨a,ha⟩ := chain_exists n hn
  have h' := chain_bound ha _ (le_refl _)
  rw [ha.2.2.1] at h'
  exact h'.trans (Nat.pow_le_pow_right (by decide) h)

lemma ball_finite (r : ℕ) : {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}.Finite :=
  (finite_Iic (2^r)).subset fun x hx => length_bound x r hx.1 hx.2

lemma layer_finite (r : ℕ) : {x : ℕ | 0 < x ∧ additionChainLength x = r}.Finite :=
  (ball_finite r).subset fun _ hx => ⟨hx.1,hx.2.le⟩

lemma ball_increment (r : ℕ) :
    {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}.ncard =
    {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}.ncard + S (r+1) := by
  have h : {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1} =
      {x : ℕ | 0 < x ∧ additionChainLength x ≤ r} ∪
      {x : ℕ | 0 < x ∧ additionChainLength x = r+1} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    omega
  rw [h, ncard_union_eq _ (ball_finite r) (layer_finite _)]
  · rfl
  · exact disjoint_left.mpr fun _ h1 h2 => (Nat.ne_of_lt (Nat.lt_succ_of_le h1.2)) h2.2

/- Count the positive numbers at distance at most r by their two
   low-bit classes. Keep 1 separate so that a parent is always positive. -/
lemma finite_preimage (A : Set ℕ) (f : ℕ → ℕ) (h : A.Finite)
    (hf : Function.Injective f) : (f ⁻¹' A).Finite :=
  h.preimage hf.injOn

lemma even_finite (r : ℕ) :
    {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r}.Finite := by
  apply (finite_preimage _ (fun x => 2*x) (ball_finite r) (by intro a b h; dsimp at h; omega)).subset
  intro x hx
  exact ⟨Nat.mul_pos (by decide) hx.1, hx.2⟩

lemma odd_finite (r : ℕ) :
    {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r}.Finite := by
  apply (finite_preimage _ (fun x => 2*x+1) (ball_finite r) (by intro a b h; dsimp at h; omega)).subset
  intro x hx
  exact ⟨Nat.succ_pos _, hx.2⟩

lemma binary_count (r : ℕ) :
    {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}.ncard =
    {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r}.ncard +
    {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r}.ncard + 1 := by
  let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r}
  let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r}
  let e := fun x : ℕ => 2*x
  let o := fun x : ℕ => 2*x+1
  have he : E.Finite := even_finite r
  have ho : O.Finite := odd_finite r
  have hi : Function.Injective e := by intro a b h; unfold e at h; omega
  have hj : Function.Injective o := by intro a b h; unfold o at h; omega
  have hn : 1 ∉ (e '' E ∪ o '' O) := by
    rintro (⟨a, _, ha⟩|⟨a, ha, ha'⟩)
    · unfold e at ha; omega
    · unfold o at ha'; have := ha.1; omega
  have hd : Disjoint (e '' E) (o '' O) := by
    apply disjoint_left.mpr
    rintro x ⟨a, _, ha⟩ ⟨b, _, hb⟩
    unfold e at ha
    unfold o at hb
    omega
  have h : {x : ℕ | 0 < x ∧ additionChainLength x ≤ r} =
      insert 1 (e '' E ∪ o '' O) := by
    ext x
    constructor
    · rintro ⟨hx, hl⟩
      by_cases h1 : x = 1
      · exact Or.inl h1
      apply mem_insert_of_mem
      rcases Nat.even_or_odd x with ⟨a,ha⟩|⟨a,ha⟩
      · have ea : e a = x := by unfold e; omega
        left
        refine ⟨a, ⟨by omega, ?_⟩, ea⟩
        rwa [show 2*a = x from ea]
      · right
        exact ⟨a, ⟨by omega, ha ▸ hl⟩, ha.symm⟩
    · rintro (rfl | ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
      · exact ⟨by decide, by rw [one_len]; omega⟩
      · exact ⟨Nat.mul_pos (by decide) ha.1, ha.2⟩
      · exact ⟨Nat.succ_pos _, ha.2⟩
  rw [h, ncard_insert_of_notMem hn ((he.image _).union (ho.image _)),
    ncard_union_eq hd (he.image _) (ho.image _),
    ncard_image_of_injective _ hi, ncard_image_of_injective _ hj]

lemma double_cover (r : ℕ) :
    {x : ℕ | 0 < x ∧ additionChainLength x ≤ r} ⊆
    {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+1} :=
  fun x hx => ⟨hx.1, (double_len x hx.1).trans (Nat.succ_le_succ hx.2)⟩

lemma suffix_cover (r : ℕ) :
    {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r} ∪
    {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r} ⊆
    {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+1} := by
  rintro x (h|h)
  · exact ⟨h.1, (succ_len _ (Nat.mul_pos (by decide) h.1)).trans (Nat.succ_le_succ h.2)⟩
  · exact ⟨h.1, Nat.le_succ_of_le h.2⟩


/-- The count two ranks above a ball exceeds that ball's entire size. -/
theorem gap_two (r : ℕ) :
    {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}.ncard < S (r+2) := by
  have hd := ncard_le_ncard (double_cover (r+1)) (even_finite _)
  have ho := ncard_le_ncard ((double_cover r).trans
    ((subset_union_left (t := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+1})).trans
      (suffix_cover (r+1)))) (odd_finite _)
  have h := (ball_increment (r+1)).symm.trans (binary_count (r+1+1))
  change _ < S (r+1+1)
  omega

theorem layer_gap_two (r : ℕ) : S r < S (r+2) :=
  (ncard_le_ncard (t := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r})
    (s := {x : ℕ | 0 < x ∧ additionChainLength x = r})
    (fun _ h => ⟨h.1, h.2.le⟩) (ball_finite r)).trans_lt (gap_two r)

theorem isolated (r : ℕ) (h : S (r+1) ≤ S r) : S (r+1) < S (r+2) :=
  h.trans_lt (layer_gap_two r)

/-- A finer obstruction compares complete sibling pairs at rank at most r+1
    against the previous ball. The two charges on the right count even
    children whose parent is late, and odd ones whose whole pair is new. -/
theorem exact_balance (r : ℕ) :
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}
    let B := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+1}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+1}
    let E' := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
    let O' := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    S (r+2) + (E ∩ O).ncard =
      S (r+1) + A.ncard + (E' \ B).ncard + (O' \ (E ∪ O)).ncard := by
  intro A B E O E' O'
  have h₁ : (E' \ B).ncard + B.ncard = E'.ncard :=
    ncard_sdiff_add_ncard_of_subset (double_cover _) (even_finite _)
  have h₂ : (O' \ (E ∪ O)).ncard + (E ∪ O).ncard = O'.ncard :=
    ncard_sdiff_add_ncard_of_subset (suffix_cover _) (odd_finite _)
  have h₃ := ncard_union_add_ncard_inter E O (even_finite _) (odd_finite _)
  have h₄ : B.ncard = A.ncard + S (r+1) := ball_increment r
  have h₅ : B.ncard = E.ncard + O.ncard + 1 := binary_count _
  have h₆ : B.ncard + S (r+2) = E'.ncard + O'.ncard + 1 :=
    (ball_increment (r+1)).symm.trans (binary_count (r+2))
  omega

/-- A failure entails more than doubling of the cumulative count. -/
theorem surge (r : ℕ) (h : S (r+2) ≤ S (r+1)) :
    2 * {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}.ncard <
    {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}.ncard := by
  have h' := gap_two r
  rw [ball_increment]
  omega

/-- Non-maximal endpoints are at most three quarters of the doubling bound. -/
lemma bounded_jump {n r : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n r a)
    (i : ℕ) (hi : i ≤ r) : a i = 2^i ∨ 4*a i ≤ 3*2^i := by
  induction i with
  | zero => exact Or.inl (by rw [ha.1, pow_zero])
  | succ i ih =>
    have ht : i ≤ r := by omega
    have h := chain_bound ha i ht
    obtain ⟨j,hj,k,hk,he⟩ := ha.2.2.2 (i+1) (by omega) hi
    rw [pow_succ, he]
    have sm : ∀ t, t < i → 2*a t ≤ 2^i := by
      intro t ht'
      rw [mul_comm]
      apply (Nat.mul_le_mul_right 2 (chain_bound ha t (by omega))).trans
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) ht'
    have hj' := chain_bound ha j (by omega)
    have hk' := chain_bound ha k (by omega)
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k
        rcases ih ht with h'|h' <;> omega
      · have := sm k (by omega)
        right
        omega
    · have := sm j (by omega)
      have hk'' := hk'.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hk))
      right
      omega

lemma doubling_prefix {n r : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n r a)
    (i : ℕ) (hi : i ≤ r) (he : a i = 2^i) :
    ∀ j ≤ i, a j = 2^j := by
  induction i with
  | zero =>
    intro j hj
    rwa [show j = 0 by omega]
  | succ i ih =>
    obtain ⟨u,hu,v,hv,hs⟩ := ha.2.2.2 _ (Nat.succ_pos _) hi
    have hu' := ha.2.1.monotoneOn (hu.le.trans hi) (Nat.le_of_succ_le hi) (Nat.le_of_lt_succ hu)
    have hv' := ha.2.1.monotoneOn (hv.le.trans hi) (Nat.le_of_succ_le hi) (Nat.le_of_lt_succ hv)
    have hb := chain_bound ha i (by omega)
    intro j hj
    by_cases hj' : j = i+1
    · rwa [hj']
    refine ih (by omega) ?_ j (by omega)
    rw [he, pow_succ] at hs
    omega

lemma large_even {n m : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n m a)
    (i : ℕ) (hi : i+3 ≤ m) (big : 2 * 2^(i+3) < 3*a (i+3)) :
    ∃ v : ℕ, a (i+3) = 2*v := by
  obtain ⟨u,hu,v,hv,hs⟩ := ha.2.2.2 (i+3) (by omega) hi
  have goal (j : ℕ) (hj : j < i+2) (hp : a (i+3) = a (i+2)+a j) :
      ∃ v : ℕ, a (i+3) = 2*v := by
    have hj' := (chain_bound ha j (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (show j ≤ i+1 by omega))
    obtain he|hb := bounded_jump ha (i+2) (by omega)
    · have e := doubling_prefix ha _ (by omega) he j hj.le
      rcases j with _|j
      · rw [pow_zero] at e
        have hh : 4 ≤ 2^(i+2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ i+2 by omega)
        rw [pow_succ 2 (i+2)] at big
        omega
      · refine ⟨2^(i+1)+2^j, ?_⟩
        rw [hp, he, e, pow_succ' 2 (i+1), pow_succ' 2 j, mul_add]
    · rw [pow_succ 2 (i+2)] at big
      rw [pow_succ 2 (i+1)] at big hb
      omega
  by_cases hu' : u = i+2
  · subst u
    by_cases hv' : v = i+2
    · subst v
      exact ⟨a (i+2), by omega⟩
    exact goal v (by omega) hs
  by_cases hv' : v = i+2
  · subst v
    exact goal u (by omega) (by omega)
  have h1 := (chain_bound ha u (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (show u ≤ i+1 by omega))
  have h2 := (chain_bound ha v (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (show v ≤ i+1 by omega))
  rw [pow_succ, pow_succ] at big
  omega

/-- An odd number above half the maximum has only one possible value. -/
lemma top_odd (r x : ℕ) (h : additionChainLength (2*x+1) ≤ r+1)
    (hx : 2^r < 2*x+1) : 2*x+1 = 2^r+1 := by
  have hx' : 0 < 2*x+1 := Nat.succ_pos _
  have hr : additionChainLength (2*x+1) = r+1 := by
    by_contra hne
    have := length_bound _ r hx' (show additionChainLength (2*x+1) ≤ r by omega)
    omega
  obtain ⟨a,ha⟩ := chain_exists _ hx'
  rw [hr] at ha
  have ha' := ha.2.2.1
  obtain ⟨u,hu,v,hv,hs⟩ := ha.2.2.2 (r+1) (by omega) (le_refl _)
  have hu' : u ≤ r := Nat.le_of_lt_succ hu
  have hv' : v ≤ r := Nat.le_of_lt_succ hv
  have ub (j : ℕ) (hj : j < r) : 2*a j ≤ 2^r := by
    rw [mul_comm]
    apply (Nat.mul_le_mul_right _ (chain_bound ha j (by omega))).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hj
  have pick : ∃ j < r, 2*x+1 = a r + a j := by
    by_cases hur : u = r
    · subst u
      exact ⟨v, lt_of_le_of_ne hv' (by intro he; rw [he] at hs; omega), by omega⟩
    · by_cases hvr : v = r
      · subst v
        exact ⟨u, by omega, by omega⟩
      · have h1 := ub u (by omega)
        have h2 := ub v (by omega)
        omega
  obtain ⟨j,hj,he⟩ := pick
  have ev (k : ℕ) (hk : 0 < k) : ∃ z : ℕ, 2^k = 2*z := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨2^k, pow_succ' _ _⟩
  obtain hmax|hb := bounded_jump ha r (by omega)
  · obtain ⟨z,hz⟩ := ev r (by omega)
    have hjp := doubling_prefix ha r (by omega) hmax j hj.le
    by_cases hj0 : j = 0
    · subst j
      rw [pow_zero] at hjp
      omega
    · obtain ⟨w, hw⟩ := ev j (by omega)
      omega
  · -- The submaximal case forces the preceding two indices.
    obtain _|r := r
    · omega
    by_cases hrj : j < r
    · have := ub j (by omega)
      have hu'' : 4*a j ≤ 2^(r+1) := by
        have hp := Nat.pow_le_pow_right (n := 2) (by decide) hrj
        have hjb := chain_bound ha j (by omega)
        rw [pow_succ] at hp ⊢
        omega
      omega
    have hjr : j = r := by omega
    subst j
    by_cases hpow : a r = 2^r
    case neg =>
      have hab := hpow
      have g := chain_bound ha r (by omega)
      obtain ⟨w,hw,y,hy,hy'⟩ := ha.2.2.2 (r+1) (by omega) (by omega)
      have hwr := ha.2.1.monotoneOn (show w ≤ r+1+1 by omega)
        (show r ≤ r+1+1 by omega) (Nat.le_of_lt_succ hw)
      have hyr := ha.2.1.monotoneOn (show y ≤ r+1+1 by omega)
        (show r ≤ r+1+1 by omega) (Nat.le_of_lt_succ hy)
      by_cases hw' : w = r
      · subst w
        by_cases hy'' : y = r
        · subst y
          rw [pow_succ] at hx ⊢
          have hbig : 2 * 2^r < 3 * a r := by omega
          by_cases hr' : r ≤ 2
          · interval_cases r <;> norm_num at * <;> omega
          obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
          rw [add_comm] at hd
          subst r
          obtain ⟨z,hz⟩ := large_even ha d (by omega) hbig
          omega
        · have hwk := chain_bound ha y (by omega)
          have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show y+1 ≤ r by omega)
          rw [pow_succ] at hp hx
          have bound := (bounded_jump ha r (by omega)).resolve_left hab
          omega
      · have hwk := chain_bound ha w (by omega)
        have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show w+1 ≤ r by omega)
        rw [pow_succ] at hp hx
        have bound := (bounded_jump ha r (by omega)).resolve_left hab
        omega
    obtain ⟨s,hs',t,ht',ht⟩ := ha.2.2.2 (r+1) (by omega) (by omega)
    have hsp := doubling_prefix ha r (by omega) hpow _ (Nat.le_of_lt_succ hs')
    have htp := doubling_prefix ha r (by omega) hpow _ (Nat.le_of_lt_succ ht')
    have hst : s = r ∨ t = r := by
      by_contra! hn
      have b1 := Nat.pow_le_pow_right (n := 2) (by decide) (show s+1 ≤ r by omega)
      have b2 := Nat.pow_le_pow_right (n := 2) (by decide) (show t+1 ≤ r by omega)
      rw [pow_succ] at b1 b2 hx
      omega
    have hex : ∃ d : ℕ, 2*x+1 = 2^(r+1) + 2^d := by
      rw [pow_succ]
      rcases hst with rfl|rfl
      · exact ⟨t, by omega⟩
      · exact ⟨s, by omega⟩
    obtain ⟨d,hd⟩ := hex
    obtain ⟨z,hz⟩ := ev (r+1) (by omega)
    by_cases hd0 : d = 0
    · rwa [hd0, pow_zero] at hd
    obtain ⟨w,hw⟩ := ev d (by omega)
    omega

lemma power_chain (r : ℕ) : IsAdditionChain (2^r) r (fun i => 2^i) := by
  refine ⟨pow_zero _, ?_, rfl, ?_⟩
  · intro i _ j _ h
    exact Nat.pow_lt_pow_right (by decide) h
  · intro i hi _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact ⟨k,k.lt_succ_self,k,k.lt_succ_self,by dsimp; rw [pow_succ, mul_two]⟩

lemma power_len (r : ℕ) : additionChainLength (2^r) = r := by
  apply (len_le (power_chain r)).antisymm
  by_contra! h
  exact (Nat.pow_lt_pow_right (a := 2) (by decide) h).not_ge
    (length_bound _ _ (by positivity) (le_refl _))

lemma top_holes (r : ℕ) :
    r+1 ≤ {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1 ∧
      r+2 < additionChainLength (2*x+1)}.ncard := by
  let f := fun j : ℕ => 2^r + 2^j
  have hf : Function.Injective f := by
    intro i j hij
    have h : 2^i = (2:ℕ)^j := Nat.add_left_cancel hij
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) h
  have inc : f '' Iic r ⊆ {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1 ∧
      r+2 < additionChainLength (2*x+1)} := by
    rintro _ ⟨j,hj,rfl⟩
    have hp : 2^(r+1) < 2*f j := by
      unfold f
      rw [pow_succ]
      have : 0 < (2:ℕ)^j := by positivity
      omega
    refine ⟨by unfold f; positivity, len_le (append (power_chain r) hj), ?_⟩
    by_contra! h
    have h' := top_odd (r+1) (f j) h (by omega)
    omega
  have hc := ncard_le_ncard inc ((ball_finite _).subset fun _ h => ⟨h.1,h.2.1⟩)
  rw [ncard_image_of_injective _ hf] at hc
  simpa using hc

lemma no_high_collision (r x : ℕ)
    (h : additionChainLength (2*x+1) ≤ r+2) : x ≤ 2^r := by
  by_contra! hn
  have hp : 2^(r+1) < 2*x := by rw [pow_succ]; omega
  have := top_odd (r+1) x h (by omega)
  omega

lemma shift_two (n : ℕ) (hn : 2 ≤ n) :
    additionChainLength (n+2) ≤ additionChainLength n + 1 := by
  obtain ⟨a,ha⟩ := chain_exists n (by omega)
  have h1 : 1 ≤ additionChainLength n := by
    by_contra! h
    have hb := length_bound n 0 (by omega) (by omega)
    simp at hb
    omega
  have ha1 : a 1 = 2 := by
    have hu := chain_bound ha 1 h1
    have hl := ha.2.1 (show 0 ∈ Iic (additionChainLength n) from Nat.zero_le _) h1
      (by decide : 0 < 1)
    rw [ha.1] at hl
    norm_num at hu
    omega
  have h := len_le (append ha h1)
  rwa [ha1] at h

lemma cancellation (r : ℕ) :
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}
    let B := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+1}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+1}
    let E' := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
    let O' := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    S (r+2) + ((E ∩ O) \ A).ncard =
      S (r+1) + (A \ O).ncard + (E' \ B).ncard + (O' \ (E ∪ O)).ncard := by
  intro A B E O E' O'
  have ha : A ⊆ E := double_cover r
  have h₁ : (A \ O).ncard + (A ∩ O).ncard = A.ncard := by
    have h := ncard_sdiff_add_ncard_of_subset
      (inter_subset_left (s := A) (t := O)) (ball_finite r)
    rw [show A \ (A ∩ O) = A \ O by ext; simp only [mem_sdiff, mem_inter_iff]; tauto] at h
    exact h
  have h₂ : ((E ∩ O) \ A).ncard + (A ∩ O).ncard = (E ∩ O).ncard := by
    have hi : A ∩ O ⊆ E ∩ O := fun _ h => ⟨ha h.1,h.2⟩
    have h := ncard_sdiff_add_ncard_of_subset hi ((even_finite (r+1)).subset
      (show E ∩ O ⊆ E from inter_subset_left))
    rwa [show (E ∩ O) \ (A ∩ O) = (E ∩ O) \ A by ext; simp only [mem_sdiff, mem_inter_iff]; tauto] at h
  have h₃ : S (r+2) + (E ∩ O).ncard =
      S (r+1) + A.ncard + (E' \ B).ncard + (O' \ (E ∪ O)).ncard := exact_balance r
  omega

lemma next_hole (O : Set ℕ) (hf : O.Finite) (x : ℕ) :
    let y := sInf {z : ℕ | x < z ∧ z ∉ O}
    x < y ∧ y ∉ O ∧ ∀ z, x < z → z < y → z ∈ O := by
  obtain ⟨M,hM⟩ := hf.bddAbove
  have ne : {z : ℕ | x < z ∧ z ∉ O}.Nonempty := by
    refine ⟨x+M+1, by omega, fun h => ?_⟩
    have := hM h
    omega
  have hm := Nat.sInf_mem ne
  exact ⟨hm.1, hm.2, fun z h h' => by
    by_contra hz
    exact (Nat.sInf_le (s := {z : ℕ | x < z ∧ z ∉ O}) ⟨h,hz⟩).not_gt h'⟩

lemma end_finite (O : Set ℕ) (hf : O.Finite) :
    {y : ℕ | y ∉ O ∧ y-1 ∈ O}.Finite := by
  obtain ⟨M,hM⟩ := hf.bddAbove
  apply (finite_Iic (M+1)).subset
  intro y hy
  have := hM hy.2
  change y ≤ M+1
  omega


/-- Only the last exceptional parent of a consecutive run is sent to
    its right endpoint. Earlier ones are counted separately. -/
lemma run_decomposition (O T : Set ℕ) (hf : O.Finite) (hs : T ⊆ O) :
    let R := {x ∈ T | ∃ z ∈ T, x < z ∧ Icc x z ⊆ O}
    let U := {y : ℕ | y ∉ O ∧ ∃ x ∈ T, x < y ∧ Ico x y ⊆ O}
    T.ncard ≤ R.ncard + U.ncard := by
  intro R U
  have ht := hf.subset hs
  have hi : R ⊆ T := fun _ h => h.1
  have hu : U ⊆ {y : ℕ | y ∉ O ∧ y-1 ∈ O} := by
    rintro y ⟨hy,x,_,hxy,hs'⟩
    exact ⟨hy,hs' ⟨by omega, by omega⟩⟩
  have fu := (end_finite O hf).subset hu
  let f := fun x : ℕ => sInf {z : ℕ | x < z ∧ z ∉ O}
  have fx (x : ℕ) (h : x ∈ T) :
      x < f x ∧ f x ∉ O ∧ Ico x (f x) ⊆ O := by
    obtain ⟨h₁,h₂,h₃⟩ := next_hole O hf x
    refine ⟨h₁,h₂,?_⟩
    rintro z ⟨hz,hz'⟩
    rcases hz.eq_or_lt with rfl|hh
    · exact hs h
    · exact h₃ z hh hz'
  have lt_case (x z : ℕ) (hx : x ∈ T \ R) (hz : z ∈ T)
      (h : f x = f z) : z ≤ x := by
    obtain ⟨_,_,hi'⟩ := fx x hx.1
    have hh := (fx z hz).1
    rw [← h] at hh
    by_contra! hc
    exact hx.2 ⟨hx.1,z,hz,hc,fun y hy => hi' ⟨hy.1, lt_of_le_of_lt hy.2 hh⟩⟩
  have h_count : (T \ R).ncard ≤ U.ncard := by
    apply ncard_le_ncard_of_injOn f _ _ fu
    · intro x hx
      obtain ⟨hl, hn, h'⟩ := fx x hx.1
      exact ⟨hn,x,hx.1,hl,h'⟩
    · intro x hx z hz h
      exact le_antisymm (lt_case z x hz hx.1 h.symm) (lt_case x z hx hz.1 h)
  have := ncard_sdiff_add_ncard_of_subset hi ht
  omega

lemma gap_sum {X Y Z : Set ℕ} (hX : X.Finite) (hY : Y.Finite)
    (h : Z ⊆ X ∪ Y) :
    (X \ Z).ncard + Z.ncard ≤ X.ncard + Y.ncard := by
  have hz := (hX.union hY).subset h
  have hi : X \ Z ⊆ X ∪ Y := fun _ hx => Or.inl hx.1
  have he := ncard_le_ncard (union_subset hi h) (hX.union hY)
  have hd : Disjoint (X \ Z) Z := disjoint_left.mpr fun _ h h' => h.2 h'
  rw [ncard_union_eq hd hX.sdiff hz] at he
  have h' := ncard_union_add_ncard_inter X Y hX hY
  omega

/-- At a gap following a run, the next odd child is available by
    appending two. If its even sibling was absent it is a new pair.
    Otherwise we can use a missing odd extension of an old parent,
    except when its even sibling is early relative to that parent. -/
lemma gap_credits (r : ℕ) :
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+1}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+1}
    let O' := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    let Y := {y : ℕ | y ∉ O ∧ y-1 ∈ O}
    ((A \ O) \ Y).ncard + (Y \ (E \ A)).ncard ≤
      (A \ O).ncard + (O' \ (E ∪ O)).ncard := by
  intro A E O O' Y
  have h : Y \ (E \ A) ⊆ (A \ O) ∪ (O' \ (E ∪ O)) := by
    rintro y ⟨⟨h₁,h₂⟩,h₃⟩
    by_cases ha : y ∈ A
    · exact Or.inl ⟨ha,h₁⟩
    right
    have hy := h₂.1
    have ht := (shift_two (2*(y-1)+1) (by omega)).trans (Nat.succ_le_succ h₂.2)
    rw [show 2*(y-1)+1+2 = 2*y+1 by omega] at ht
    exact ⟨⟨by omega,ht⟩, fun hm => hm.elim (fun he => h₃ ⟨he,ha⟩) h₁⟩
  have he := gap_sum (ball_finite r).sdiff (odd_finite (r+2)).sdiff h
  have hs : (A \ O) \ Y ⊆ (A \ O) \ (Y \ (E \ A)) :=
    fun _ hx => ⟨hx.1,fun hy => hx.2 hy.1⟩
  have hm := ncard_le_ncard hs (ball_finite r).sdiff.sdiff
  exact (Nat.add_le_add_right hm _).trans he

/-- Count holes outside the range of possible odd children. All
    r+1 last-block powers give holes, and at most one is just after
    a run. The others are kept in reserve for strictness. -/
lemma high_reserve (r : ℕ) :
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    let Y := {y : ℕ | y ∉ O ∧ y-1 ∈ O}
    (((A \ O) \ Y) ∩ Iic (2^r+1)).ncard + r ≤ ((A \ O) \ Y).ncard := by
  intro A O Y
  let C := (A \ O) \ Y
  let W := C ∩ Iic (2^r+1)
  let f := fun i : ℕ => 2^r + 2^(i+1)
  have hi : Function.Injective f := by
    intro i j hij
    apply Nat.succ.inj
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_left_cancel hij)
  have hin (i : ℕ) (h : i ∈ Iio r) : f i ∈ C \ W := by
    have hi' : 2 ≤ (2:ℕ)^(i+1) :=
      Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ i+1 by omega)
    have hl : 2^r+1 < f i := by unfold f; omega
    have hh : f i ∈ A :=
      ⟨by unfold f; positivity, len_le (append (power_chain r) (show i+1 ≤ r from h))⟩
    have ho : f i ∉ O := fun he => (show 2^r < f i by omega).not_ge
      (no_high_collision r (f i) he.2)
    have hy : f i ∉ Y := fun he => (show 2^r < f i-1 by omega).not_ge
      (no_high_collision r (f i-1) he.2.2)
    exact ⟨⟨⟨hh,ho⟩,hy⟩,fun hw => hl.not_ge hw.2⟩
  have fc : C.Finite := (ball_finite _).sdiff.sdiff
  have hcount := ncard_le_ncard_of_injOn f hin hi.injOn fc.sdiff
  have h : r ≤ (C \ W).ncard := by simpa using hcount
  have hw : W ⊆ C := inter_subset_left
  have hd := ncard_sdiff_add_ncard_of_subset hw fc
  change W.ncard + r ≤ C.ncard
  omega

lemma sdiff_balance {U G : Set ℕ} (hu : U.Finite) (hg : G.Finite) :
    U.ncard + (G \ U).ncard = G.ncard + (U \ G).ncard := by
  have hu' := ncard_sdiff_add_ncard_of_subset
    (inter_subset_left (s := U) (t := G)) hu
  have hg' := ncard_sdiff_add_ncard_of_subset
    (inter_subset_right (s := U) (t := G)) hg
  rw [show U \ (U ∩ G) = U \ G by ext; simp only [mem_sdiff, mem_inter_iff]; tauto] at hu'
  rw [show G \ (U ∩ G) = G \ U by ext; simp only [mem_sdiff, mem_inter_iff]; tauto] at hg'
  omega

/-- The only debits are repeats within a run, and occupied runs
    whose right endpoint is blocked. The high region contributes r. -/
theorem runs_bound (r : ℕ) :
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    let T := (E ∩ O) \ A
    let R := {x ∈ T | ∃ z ∈ T, x < z ∧ Icc x z ⊆ O}
    let U := {y : ℕ | y ∉ O ∧ ∃ x ∈ T, x < y ∧ Ico x y ⊆ O}
    let Y := {y : ℕ | y ∉ O ∧ y-1 ∈ O}
    let G := Y \ (E \ A)
    let W := ((A \ O) \ Y) ∩ Iic (2^r+1)
    S (r+2) + r + W.ncard + (G \ U).ncard ≤
      S (r+3) + R.ncard + (U \ G).ncard := by
  intro A E O T R U Y G W
  let B := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+2}
  let E' := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+3}
  let O' := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+3}
  have fo : O.Finite := odd_finite _
  have fy : Y.Finite := end_finite _ fo
  have fu : U.Finite := by
    apply fy.subset
    rintro y ⟨h,x,_,hxy,hi⟩
    exact ⟨h,hi ⟨by omega, by omega⟩⟩
  have fg : G.Finite := fy.sdiff
  have eq := sdiff_balance fu fg
  have can : S (r+3) + T.ncard = S (r+2) + (A \ O).ncard + (E' \ B).ncard +
      (O' \ (E ∪ O)).ncard := cancellation (r+1)
  have rd : T.ncard ≤ R.ncard + U.ncard :=
    run_decomposition O T fo (fun _ h => h.1.2)
  have gap : ((A \ O) \ Y).ncard + G.ncard ≤
      (A \ O).ncard + (O' \ (E ∪ O)).ncard := gap_credits (r+1)
  have reserve : W.ncard + r ≤ ((A \ O) \ Y).ncard := high_reserve r
  omega

/- A chain with an initial table 1 through b can store any number
   of the next base-b digits. A value already in the table costs
   no new addition. The current value need not be the last entry
   until the first digit update that exceeds b. -/
lemma table_chain (b : ℕ) (hb : 0 < b) :
    IsAdditionChain b (b-1) (fun i => i+1) := by
  refine ⟨rfl, ?_, by dsimp; omega, ?_⟩
  · intro i _ j _ h
    exact Nat.add_lt_add_right h _
  · intro i hi _
    exact ⟨i-1, by omega, 0, hi, by dsimp; omega⟩

lemma extend_any {n r : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n r a)
    {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (he : n < a i + a j) :
    IsAdditionChain (a i + a j) (r+1) (fun t => if t ≤ r then a t else a i + a j) := by
  refine ⟨by simp [ha.1], ?_, by simp, ?_⟩
  · intro u _ v hv huv
    change v ≤ r+1 at hv
    have hu : u ≤ r := by omega
    simp only [if_pos hu]
    split
    · exact ha.2.1 hu (by assumption) huv
    · have h := ha.2.1.monotoneOn hu (le_refl r) hu
      rw [ha.2.2.1] at h
      exact h.trans_lt he
  · intro t ht htr
    by_cases h : t ≤ r
    · obtain ⟨k,hk,l,hl,eq⟩ := ha.2.2.2 t ht h
      exact ⟨k,hk,l,hl,by simp only [if_pos h, if_pos (hk.le.trans h),
        if_pos (hl.le.trans h), eq]⟩
    · exact ⟨i,by omega,j,by omega,by simp only [if_neg h,if_pos hi,if_pos hj]⟩

lemma prefix_length {n r : ℕ} {a : ℕ → ℕ} (ha : IsAdditionChain n r a)
    {j : ℕ} (hj : j ≤ r) : additionChainLength (a j) ≤ j := by
  apply len_le (a := a)
  exact ⟨ha.1, ha.2.1.mono (Iic_subset_Iic.mpr hj), rfl,
    fun i hi hi' => ha.2.2.2 i hi (hi'.trans hj)⟩


/-- The elementary block method. A table of length 2^k suffices
    for m additional digits of k bits each. -/
lemma digit_bound (k m x : ℕ) (hx : 0 < x) (hsize : x ≤ (2^k)^(m+1)) :
    additionChainLength x ≤ 2^k-1 + (k+1)*m := by
  let b : ℕ := 2^k
  have hb : 0 < b := by unfold b; positivity
  let P := fun y c : ℕ => ∃ s ≤ c, ∃ a : ℕ → ℕ,
      IsAdditionChain (max b y) s a ∧
      (∀ j, 0 < j → j ≤ b → ∃ i ≤ s, a i = j) ∧
      ∃ i ≤ s, a i = y
  have tab (y : ℕ) (hy : 0 < y) (hyb : y ≤ b) : P y (b-1) := by
    refine ⟨_, le_refl _, fun i => i+1, ?_, ?_, y-1, by omega, by dsimp; omega⟩
    · rw [max_eq_left hyb]
      exact table_chain b hb
    · exact fun j hj hj' => ⟨j-1, by omega, by dsimp; omega⟩
  have relax (y c c' : ℕ) (h : P y c) (hle : c ≤ c') : P y c' := by
    obtain ⟨s,hs,a,ha⟩ := h
    exact ⟨s,hs.trans hle,a,ha⟩
  have push (y c d : ℕ) (hy : 0 < y) (h : P y c) (hbc : b-1 ≤ c)
      (hd : 0 < d) (ht : d ≤ b ∨ d = y) : P (y+d) (c+1) := by
    by_cases hsmall : y+d ≤ b
    · exact relax _ _ _ (tab _ (by omega) hsmall) (by omega)
    obtain ⟨s,hs,a,ha,htbl,i,hi,hiy⟩ := h
    obtain ⟨j,hj,hjd⟩ : ∃ j ≤ s, a j = d := by
      rcases ht with hl|rfl
      · exact htbl _ hd hl
      · exact ⟨i,hi,hiy⟩
    refine ⟨s+1,by omega,fun t => if t ≤ s then a t else a i + a j,
      ?_, ?_, s+1, le_refl _, by simp [hiy,hjd]⟩
    · rw [show max b (y+d) = a i + a j by omega]
      exact extend_any ha hi hj (by omega)
    · intro t ht' htb
      obtain ⟨q,hq,hqt⟩ := htbl t ht' htb
      exact ⟨q,by omega,by simp [hq,hqt]⟩
  have scale (y c : ℕ) (hy : 0 < y) (h : P y c) (hbc : b-1 ≤ c) (u : ℕ) :
      P (y * 2^u) (c+u) := by
    induction u with
    | zero => simpa
    | succ u ih =>
      rw [pow_succ, ← mul_assoc, mul_two, ← Nat.add_assoc]
      exact push _ _ _ (by positivity) ih (by omega) (by positivity) (Or.inr rfl)
  have all (t y : ℕ) (hy : 0 < y) (hs : y ≤ b^(t+1)) :
      P y (b-1 + (k+1)*t) := by
    induction t generalizing y with
    | zero =>
      rw [pow_one] at hs
      simpa using tab y hy hs
    | succ t ih =>
      by_cases hyb : y ≤ b
      · exact relax _ _ _ (tab y hy hyb) (by omega)
      rw [pow_succ b (t+1)] at hs
      have hp : 0 < y / b := Nat.div_pos (by omega) hb
      have hq : y / b ≤ b^(t+1) := by
        have hmul := (Nat.div_mul_le_self y b).trans hs
        exact Nat.le_of_mul_le_mul_right hmul hb
      have hd : P (y / b * b) (b-1 + (k+1)*t + k) :=
        scale _ _ hp (ih _ hp hq) (by omega) k
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have hdiv := Nat.div_add_mod y b
      rw [Nat.mul_comm b] at hdiv
      by_cases hz : y % b = 0
      · have hz' : y / b * b = y := by omega
        rw [hz'] at hd
        exact relax _ _ _ hd (by omega)
      have hq' := push _ _ (y % b) (Nat.mul_pos hp hb) hd (by omega)
        (by omega) (Or.inl (Nat.mod_lt y hb).le)
      rw [hdiv, Nat.add_assoc] at hq'
      exact hq'
  obtain ⟨s,hs,a,ha,_,i,hi,hi'⟩ := all m x hx hsize
  have h := prefix_length ha hi
  rw [hi'] at h
  exact h.trans (hi.trans hs)

/-- An exponential lower bound for each exact layer. -/
theorem digit_count (k m r : ℕ) (hr : 2^k-1 + (k+1)*m ≤ r) :
    (2^k)^(m+1) < S (r+2) := by
  have h : Icc 1 ((2^k)^(m+1)) ⊆ {x : ℕ | 0 < x ∧ additionChainLength x ≤ r} :=
    fun x hx => ⟨hx.1, (digit_bound k m x hx.1 hx.2).trans hr⟩
  have hc := (ncard_le_ncard h (ball_finite r)).trans_lt (gap_two r)
  simpa using hc

open Filter Topology

theorem layer_upper (r : ℕ) : S r ≤ 2^r := by
  have h : {x : ℕ | 0 < x ∧ additionChainLength x = r} ⊆ Icc 1 (2^r) :=
    fun x hx => ⟨hx.1, length_bound x r hx.1 hx.2.le⟩
  simpa [S] using ncard_le_ncard h

theorem layer_pos (r : ℕ) : 0 < S r := by
  apply (ncard_pos (layer_finite r)).mpr
  exact ⟨2^r, by positivity, power_len r⟩

/-- The count in every sufficiently large layer beats each strictly
    smaller exponential base. -/
theorem exponential (c : ℝ) (hc : 1 < c) (hc₂ : c < 2) :
    ∀ᶠ r : ℕ in atTop, c^r < (S r : ℝ) := by
  have hc₀ : 0 < c := by linarith
  have hratio : 1 < 2/c := (one_lt_div hc₀).mpr hc₂
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt c hratio
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_succ'] at hk
  let d := (2:ℝ)^k / c^(k+1)
  have hd : 1 < d := (one_lt_div (by positivity)).mpr hk
  let start : ℕ := 2^k+1
  obtain ⟨m₀,hm₀⟩ := pow_unbounded_of_one_lt (c^start) hd
  filter_upwards [eventually_ge_atTop (start + (k+1)*m₀)] with r hr
  let m := (r-start)/(k+1)
  have hml : m₀ ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; omega)
  have hm : (k+1)*m + (r-start)%(k+1) = r-start := Nat.div_add_mod _ _
  have hfreq : (r-start)%(k+1) < k+1 := Nat.mod_lt _ (by omega)
  have hstart : start = 2^k+1 := rfl
  have hpow : 0 < (2:ℕ)^k := by positivity
  have htop : r ≤ start + (k+1)*(m+1) := by rw [Nat.mul_succ]; omega
  have hl := digit_count k m (r-2) (by omega)
  rw [show r-2+2 = r by omega] at hl
  have hu : c^start < d^(m+1) := hm₀.trans_le (pow_le_pow_right₀ hd.le (by omega))
  unfold d at hu
  rw [div_pow, lt_div_iff₀ (by positivity)] at hu
  apply (pow_le_pow_right₀ hc.le htop).trans_lt
  rw [pow_add, pow_mul]
  exact hu.trans (by exact_mod_cast hl)

/-- The logarithmic exponential rate exists even for exact lengths. -/
theorem rate :
    Tendsto (fun r : ℕ => Real.log (S r : ℝ) / (r:ℝ)) atTop (𝓝 (Real.log 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨a,ha,ha'⟩ := exists_between (show max t 0 < Real.log 2 from
      max_lt ht (Real.log_pos (by norm_num)))
    have he : Real.exp a < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp ha'
    have ha₀ := lt_of_le_of_lt (le_max_right _ _) ha
    filter_upwards [exponential (Real.exp a) (Real.one_lt_exp_iff.mpr ha₀) he,
      eventually_gt_atTop 0] with r h hr
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hlog := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_exp] at hlog
    apply (lt_div_iff₀ hr').mpr
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left ((le_max_left _ _).trans_lt ha) hr').trans hlog
  · intro t ht
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have hu : (S r:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast layer_upper r
    have hlog := Real.log_le_log (by exact_mod_cast layer_pos r) hu
    rw [Real.log_pow] at hlog
    apply (div_lt_iff₀ hr').mpr
    rw [mul_comm]
    exact hlog.trans_lt (mul_lt_mul_of_pos_left ht hr')


/-- In every late interval [kn,(k+1)n) some single step grows by
    more than c, for any fixed k and 1 < c < 2. -/
theorem fast_steps (k : ℕ) (c : ℝ) (hc : 1 < c) (hc₂ : c < 2) :
    ∀ᶠ n : ℕ in atTop, ∃ i ∈ Ico (k*n) ((k+1)*n), c*(S i:ℝ) < (S (i+1):ℝ) := by
  have hp : 0 < c := by linarith
  let b := (2:ℝ)^k * c
  have hb : 1 < b := one_lt_mul_of_le_of_lt (one_le_pow₀ (by norm_num)) hc
  have hb' : b < (2:ℝ)^(k+1) := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left hc₂ (by positivity)
  let a := Real.exp (Real.log b / (k+1:ℕ))
  have hk' : (0:ℝ) < ((k+1 : ℕ):ℝ) := by positivity
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hb) hk')
  have ha' : a < 2 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)).mp
    apply (div_lt_iff₀ hk').mpr
    rw [mul_comm, ← Real.log_pow]
    exact Real.log_lt_log (zero_lt_one.trans hb) hb'
  have he : a^(k+1) = b := by
    unfold a
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk'.ne', Real.exp_log (zero_lt_one.trans hb)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (exponential a ha ha')
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := hN ((k+1)*n) (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [pow_mul, he] at h
  by_contra! hfail
  have sub (j : ℕ) (hj : j ≤ n) :
      (S (k*n+j) : ℝ) ≤ c^j * S (k*n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hu := hfail (k*n+j) ⟨by omega,by rw [Nat.succ_mul]; omega⟩
      rw [pow_succ', mul_assoc, ← Nat.add_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_left (ih (by omega)) hp.le)
  have hn' := sub n (le_refl _)
  rw [Nat.succ_mul] at h
  have upper : (S (k*n) : ℝ) ≤ (2:ℝ)^(k*n) := by exact_mod_cast layer_upper _
  refine h.not_ge (hn'.trans ?_)
  unfold b
  rw [mul_pow, ← pow_mul, mul_comm ((2:ℝ)^(k*n))]
  exact mul_le_mul_of_nonneg_left upper (by positivity)

lemma starting (n : ℕ) (hn : n ≤ 1) : S (n+1) < S (n+2) := by
  by_contra! h
  have hs := surge n h
  have up : {x : ℕ | 0 < x ∧ additionChainLength x ≤ n+1}.ncard ≤ 2^(n+1) := by
    have hsub : {x : ℕ | 0 < x ∧ additionChainLength x ≤ n+1} ⊆ Icc 1 (2^(n+1)) :=
      fun x hx => ⟨hx.1, length_bound x _ hx.1 hx.2⟩
    simpa using ncard_le_ncard hsub
  have lo : 2^n ≤ {x : ℕ | 0 < x ∧ additionChainLength x ≤ n}.ncard := by
    have hsub : Icc 1 (2^n) ⊆ {x : ℕ | 0 < x ∧ additionChainLength x ≤ n} := by
      intro x hx
      rcases hx with ⟨h₁,h₂⟩
      refine ⟨h₁, (len_le (table_chain x h₁)).trans ?_⟩
      interval_cases n <;> norm_num at * <;> omega
    simpa using ncard_le_ncard hsub (ball_finite n)
  rw [pow_succ] at up
  omega

/-- The only parents needing a comparison lie between the block
    lower bound and the last possible odd child. -/
lemma window (r : ℕ) :
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    {x ∈ (E ∩ O) \ A | x ≤ 2^r ∧
      ∀ k m : ℕ, 2^k-1 + (k+1)*m ≤ r+1 → (2^k)^(m+1) < x} =
      (E ∩ O) \ A := by
  intro A E O
  refine subset_antisymm (fun _ hx => hx.1) ?_
  intro x hx
  refine ⟨hx,no_high_collision r x hx.1.2.2, ?_⟩
  intro k m ht
  by_contra! h
  exact hx.2 ⟨hx.1.1.1,(digit_bound k m x hx.1.1.1 h).trans ht⟩

/-- Every paired exception contributes at most one debit. -/
lemma without_reserves (r : ℕ) :
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    S (r+2) + (r+1) ≤ S (r+3) + ((E ∩ O) \ A).ncard := by
  intro A E O
  have hh : {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1 ∧
      r+2 < additionChainLength (2*x+1)} ⊆ A \ O := by
    intro x hx
    exact ⟨⟨hx.1,hx.2.1⟩,fun h => (Nat.not_lt.mpr h.2) hx.2.2⟩
  have he : r+1 ≤ (A \ O).ncard :=
    (top_holes r).trans (ncard_le_ncard hh (ball_finite _).sdiff)
  have hc := cancellation (r+1)
  change S (r+3) + ((E ∩ O) \ A).ncard = S (r+2) + (A \ O).ncard + _ + _ at hc
  omega

lemma short_three (n : ℕ) (hn : 0 < n) (hu : n ≤ 8) :
    additionChainLength n ≤ 4 := by
  have su := succ_len 6 (by decide)
  have h6 := len_le (append (power_chain 2) (show 1 ≤ 2 by decide))
  norm_num at h6 su
  interval_cases n
  · rw [one_len]; decide
  · exact (power_len 1).le.trans (by decide)
  · exact (len_le (table_chain 3 (by decide))).trans (by decide)
  · exact (power_len 2).le.trans (by decide)
  · exact (len_le (table_chain 5 (by decide))).trans (by decide)
  · omega
  · omega
  · exact (power_len 3).le.trans (by decide)

lemma chain_fifteen : additionChainLength 15 ≤ 5 := by
  have h3 := table_chain 3 (by decide)
  have h5 := append h3 (show 1 ≤ 3-1 by decide)
  have h10 := append h5 (le_refl _)
  exact len_le (append h10 (show 3 ≤ 4 by decide))

lemma short_four (n : ℕ) (hn : 0 < n) (hu : n ≤ 16) :
    additionChainLength n ≤ 5 := by
  by_cases h : n ≤ 8
  · exact (short_three n hn h).trans (by decide)
  have h10 := len_le (append (power_chain 3) (show 1 ≤ 3 by decide))
  have h12 := len_le (append (power_chain 3) (show 2 ≤ 3 by decide))
  norm_num at h10 h12
  have h11 := succ_len 10 (by decide)
  have h13 := succ_len 12 (by decide)
  have h14 := double_len 7 (by decide)
  have h7 := short_three 7 (by decide) (by decide)
  norm_num at h11 h13 h14
  have h9 := len_le (append (power_chain 3) (show 0 ≤ 3 by decide))
  have h16 := power_len 4
  norm_num at h9 h16
  have h15 := chain_fifteen
  interval_cases n <;> omega


lemma short_band (r : ℕ) (hr : r ≤ 4) (x : ℕ) (hx : 0 < x) (hu : x ≤ 2^r) :
    additionChainLength x ≤ r+1 := by
  by_cases h3 : r = 3
  · subst r; exact short_three x hx hu
  by_cases h4 : r = 4
  · subst r; exact short_four x hx hu
  apply (len_le (table_chain x hx)).trans
  interval_cases r <;> norm_num at hu <;> omega

lemma first_rows (r : ℕ) (hr : r ≤ 4) : S (r+2) < S (r+3) := by
  let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
  let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
  let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
  have hem : (E ∩ O) \ A = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨⟨he,ho⟩,ha⟩
    exact ha ⟨he.1,short_band r hr x he.1 (no_high_collision r x ho.2)⟩
  have hc : S (r+2) + (r+1) ≤ S (r+3) + ((E ∩ O) \ A).ncard := without_reserves r
  rw [hem,ncard_empty] at hc
  omega

end Utz

/-- Among the exceptional parents in each run, all except the last
    can be counted against unused missing odd extensions. -/
def H1 : Prop :=
  ∀ r : ℕ, 5 ≤ r →
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    let T := {x ∈ (E ∩ O) \ A | x ≤ 2^r ∧
      ∀ k m : ℕ, 2^k-1 + (k+1)*m ≤ r+1 → (2^k)^(m+1) < x}
    let R := {x ∈ T | ∃ z ∈ T, x < z ∧ Icc x z ⊆ O}
    let Y := {y : ℕ | y ∉ O ∧ y-1 ∈ O}
    let W := ((A \ O) \ Y) ∩ Iic (2^r+1)
    R.ncard ≤ W.ncard

/-- The number of occupied runs with a blocked endpoint is at most
    the number of unoccupied runs with an available endpoint. -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r →
    let A := {x : ℕ | 0 < x ∧ additionChainLength x ≤ r+1}
    let E := {x : ℕ | 0 < x ∧ additionChainLength (2*x) ≤ r+2}
    let O := {x : ℕ | 0 < x ∧ additionChainLength (2*x+1) ≤ r+2}
    let T := {x ∈ (E ∩ O) \ A | x ≤ 2^r ∧
      ∀ k m : ℕ, 2^k-1 + (k+1)*m ≤ r+1 → (2^k)^(m+1) < x}
    let U := {y : ℕ | y ∉ O ∧ ∃ x ∈ T, x < y ∧ Ico x y ⊆ O}
    let Y := {y : ℕ | y ∉ O ∧ y-1 ∈ O}
    let G := Y \ (E \ A)
    (U \ G).ncard ≤ (G \ U).ncard

theorem main : H1 → H2 → type_of% @OMA.S_utz_addition_chain_length_counts.main := by
  intro h₁ h₂ n hn
  obtain _|n := n
  · omega
  obtain _|r := n
  · exact Utz.starting 0 (by decide)
  change S (r+2) < S (r+3)
  by_cases he : r ≤ 4
  · exact Utz.first_rows r he
  have hr : 5 ≤ r := by omega
  have a := h₁ r hr
  have b := h₂ r hr
  have hw := Utz.window r
  have hc := Utz.runs_bound r
  dsimp only at a b hw hc
  rw [hw] at a b
  omega
end OMA.R_utz_addition_chain_length_counts_R1
