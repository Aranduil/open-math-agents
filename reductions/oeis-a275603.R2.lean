import OMAStatements.S_oeis_a275603

-- Reduction oeis-a275603.R2 of A275603: The concatenation of a(n) and |a(n)-a(n+1)| is prime. Terms are distinct. This is the lexicographically first sequence with this p
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A275603
-- The indexing lemmas through mem_terms_has_index are from @EN1AK, reductions/oeis-a275603.R1.lean.

/-!
A finite test for coverage that uses only the graph of prime
concatenations. Write x → y for the primality of x followed by
the decimal digits of |x-y|, where x ≠ y.

If m is omitted, any visited y with y → m has a successor strictly
below m. These successors are distinct. In particular a single
forbidden set of at most m−1 labels includes every such y.

If x → y → m with y outside this forbidden set, a visit to x must
use a successor at most y. There are only B possible positive
successors up to B. Also consecutive terms alternate parity.
The lemma largeSuccessor turns these facts into a counting test.

The independent finite version deadline gives an explicit time bound
using m paths per ordinary row. In the asymptotic reduction just
one path is required per ordinary row, avoiding a fixed forbidden
set. Both estimates in the reduction involve only the static graph.
-/
namespace OMA.R_oeis_a275603_R2

open OMA.S_oeis_a275603

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma a_succ (n : ℕ) : a (n + 1) = (terms n).headD 0 := by
  unfold a
  have hlen : n < (terms (n + 1)).length := by rw [terms_length]; omega
  rw [show n + 1 - 1 = n by omega, List.getD_reverse _ hlen, terms_length]
  have hi : n + 1 + 1 - 1 - n = 1 := by omega
  rw [hi]
  change (next (terms n) :: terms n).getD 1 0 = (terms n).headD 0
  cases terms n <;> rfl

private lemma head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  have hlen := terms_length k
  cases h : terms k with
  | nil => rw [h] at hlen; simp at hlen
  | cons z l => simp

private lemma head_mem_of_le {j k : ℕ} (h : j ≤ k) : (terms j).headD 0 ∈ terms k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simpa using head_mem j
  | succ d ih =>
    rw [Nat.add_succ, terms]
    exact List.mem_cons_of_mem _ ih

private lemma mem_terms_has_index {m : ℕ} : ∀ {k : ℕ}, m ∈ terms k →
    ∃ j ≤ k, m = (terms j).headD 0 := by
  intro k
  induction k with
  | zero =>
    intro hm
    simp [terms] at hm
    subst m
    exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    intro hm
    rw [terms] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨k + 1, le_rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih hm
      exact ⟨j, by omega, rfl⟩

open Finset

lemma alternating {x y : ℕ} (hx : 0 < x) (hne : x ≠ y) (hp : P x y) :
    x % 2 ≠ y % 2 := by
  let d := Int.natAbs ((x:ℤ) - y)
  let t := (Nat.digits 10 d).length
  have hd : d ≠ 0 := by unfold d; omega
  have ht : 0 < t := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hd)
  have hg : 10^1 ≤ (10:ℕ)^t := Nat.pow_le_pow_right (by decide) ht
  have hm := Nat.le_mul_of_pos_left (10^t) hx
  have he : 2 ∣ x * 10^t := dvd_mul_of_dvd_right (dvd_pow (by decide) ht.ne') x
  change Nat.Prime (x * 10^t + d) at hp
  have := hp.eq_two_or_odd
  unfold d at *
  omega

lemma greedy {i y : ℕ} (hy : 0 < y) (hn : y ∉ terms i)
    (hp : P ((terms i).headD 0) y) : (terms (i+1)).headD 0 ≤ y :=
  Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧ P ((terms i).headD 0) m}) ⟨hy, hn, hp⟩

lemma confinedStep {N L i : ℕ} (hi : i < L) (hx : (terms i).headD 0 ∈ Icc 1 N)
    (deg : ∀ x ∈ Icc 1 N, ∃ S : Finset ℕ, L < S.card ∧
      ∀ y ∈ S, y ∈ Icc 1 N ∧ P x y) :
    (terms (i+1)).headD 0 ∈ Icc 1 N ∧ (terms (i+1)).headD 0 ∉ terms i ∧
    P ((terms i).headD 0) ((terms (i+1)).headD 0) := by
  obtain ⟨S, hc, hs⟩ := deg _ hx
  have ht : (terms i).toFinset.card < S.card :=
    lt_of_le_of_lt ((List.toFinset_card_le _).trans ((terms_length i).le.trans hi)) hc
  obtain ⟨y, hy, hn⟩ := exists_mem_notMem_of_card_lt_card ht
  have hny : y ∉ terms i := by simpa using hn
  obtain ⟨hyI, hp⟩ := hs y hy
  obtain ⟨hy₁, hy₂⟩ := mem_Icc.mp hyI
  have ht' : 0 < next (terms i) ∧ next (terms i) ∉ terms i ∧
      P ((terms i).headD 0) (next (terms i)) :=
    Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧ P ((terms i).headD 0) m})
      ⟨y, hy₁, hny, hp⟩
  exact ⟨mem_Icc.mpr ⟨ht'.1, (greedy hy₁ hny hp).trans hy₂⟩, ht'.2⟩

lemma confined {N L : ℕ} (hN : 1 ≤ N)
    (deg : ∀ x ∈ Icc 1 N, ∃ S : Finset ℕ, L < S.card ∧
      ∀ y ∈ S, y ∈ Icc 1 N ∧ P x y) :
    ∀ i ≤ L, (terms i).headD 0 ∈ Icc 1 N := by
  intro i
  induction i with
  | zero => exact fun _ => mem_Icc.mpr ⟨le_rfl, hN⟩
  | succ i ih => exact fun hi => (confinedStep hi (ih (by omega)) deg).1

lemma localInjective {L : ℕ}
    (fresh : ∀ i < L, (terms (i+1)).headD 0 ∉ terms i)
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (he : (terms i).headD 0 = (terms j).headD 0) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · cases j with
    | zero => omega
    | succ j =>
      exfalso; apply fresh j hj
      rw [← he]
      exact head_mem_of_le (by omega)
  · exact h
  · cases i with
    | zero => omega
    | succ i =>
      exfalso; apply fresh i hi
      rw [he]
      exact head_mem_of_le (by omega)

/-- If m is still absent, at most m−1 visited vertices before time i
can point to m. Each of them consumes a different smaller successor. -/
lemma scarce {m i : ℕ} (hm : 0 < m) (habs : m ∉ terms i)
    (pos : ∀ j ≤ i, 0 < (terms j).headD 0)
    (fresh : ∀ j < i, (terms (j+1)).headD 0 ∉ terms j)
    (S : Finset ℕ) (hs : ∀ y ∈ S, P y m ∧ ∃ j < i, y = (terms j).headD 0) :
    S.card < m := by
  let A := (range i).filter fun j => (terms (j+1)).headD 0 < m
  have hsub : S ⊆ A.image (fun j => (terms j).headD 0) := by
    intro y hy
    obtain ⟨hp, j, hj, rfl⟩ := hs y hy
    have hnj : m ∉ terms j := by
      intro hin
      obtain ⟨t, ht, rfl⟩ := mem_terms_has_index hin
      exact habs (head_mem_of_le (by omega))
    have hle := greedy hm hnj hp
    have hne : (terms (j+1)).headD 0 ≠ m := by
      intro he
      exact habs (he ▸ head_mem_of_le (show j+1 ≤ i by omega))
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, lt_of_le_of_ne hle hne⟩, rfl⟩
  have hu : A.card ≤ (Ico 1 m).card := by
    apply card_le_card_of_injOn (fun j => (terms (j+1)).headD 0)
    · intro j hj
      have hc := mem_filter.mp hj
      exact mem_Ico.mpr ⟨pos _ (mem_range.mp hc.1), hc.2⟩
    · intro j hj k hk he
      exact Nat.succ.inj (localInjective fresh
        (mem_range.mp (mem_filter.mp hj).1) (mem_range.mp (mem_filter.mp hk).1) he)
  have := (card_le_card hsub).trans (card_image_le.trans hu)
  rw [Nat.card_Ico] at this
  omega

lemma forceSmall {B m i : ℕ} (hm : 0 < m) (habs : m ∉ terms i)
    (pos : ∀ j ≤ i, 0 < (terms j).headD 0)
    (fresh : ∀ j < i, (terms (j+1)).headD 0 ∉ terms j)
    (paths : ∃ S : Finset ℕ, m ≤ S.card ∧ ∀ y ∈ S,
      y ∈ Icc 1 B ∧ y ≠ (terms i).headD 0 ∧ P ((terms i).headD 0) y ∧ P y m) :
    (terms (i+1)).headD 0 ≤ B := by
  obtain ⟨S, hS, hp⟩ := paths
  by_contra hn
  apply (not_lt.mpr hS)
  apply scarce hm habs pos fresh S
  intro y hy
  obtain ⟨hi, hne, hxy, hym⟩ := hp y hy
  have hmem : y ∈ terms i := by
    by_contra hn'
    exact hn ((greedy (mem_Icc.mp hi).1 hn' hxy).trans (mem_Icc.mp hi).2)
  obtain ⟨j, hj, he⟩ := mem_terms_has_index hmem
  exact ⟨hym, j, lt_of_le_of_ne hj (by rintro rfl; exact hne he), he⟩

lemma manyParity (w : ℕ → ℕ) (m K : ℕ) (halt : ∀ i < 2*K, w i % 2 ≠ w (i+1) % 2) :
    K ≤ ((range (2*K)).filter fun i => w i % 2 = m % 2).card := by
  let f := fun i => if w (2*i) % 2 = m % 2 then 2*i else 2*i+1
  conv_lhs => rw [← card_range K]
  apply card_le_card_of_injOn f
  · intro i hi
    have hl := mem_range.mp hi
    have := halt (2*i) (by omega)
    have he : w (f i) % 2 = m % 2 := by unfold f; split <;> omega
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold f; split <;> omega), he⟩
  · intro i _ j _ he
    unfold f at he
    split at he <;> split at he <;> omega

/-- In the controlled interval, some nonexceptional row of the chosen
parity must use a successor larger than B. -/
lemma largeSuccessor (m N B R : ℕ) (hN : 1 ≤ N)
    (deg : ∀ x ∈ Icc 1 N, ∃ S : Finset ℕ, 2*(B+R+1) < S.card ∧
      ∀ y ∈ S, y ∈ Icc 1 N ∧ P x y)
    (E : Finset ℕ) (hE : E.card ≤ R)
    (low : ∀ i < 2*(B+R+1), (terms i).headD 0 % 2 = m % 2 →
      (terms i).headD 0 ∉ E → (terms (i+1)).headD 0 ≤ B) : False := by
  let K := B+R+1
  let L := 2*K
  let w := fun i => (terms i).headD 0
  have bound : ∀ i ≤ L, w i ∈ Icc 1 N := confined hN deg
  have pos : ∀ i ≤ L, 0 < w i := fun i hi => (mem_Icc.mp (bound i hi)).1
  have fresh : ∀ i < L, w (i+1) ∉ terms i :=
    fun i hi => (confinedStep hi (bound i hi.le) deg).2.1
  have inj {i j} (hi : i ≤ L) (hj : j ≤ L) (he : w i = w j) : i = j :=
    localInjective fresh hi hj he
  have alt : ∀ i < L, w i % 2 ≠ w (i+1) % 2 := by
    intro i hi
    exact alternating (pos i hi.le) (fun he =>
      (Nat.ne_of_lt (Nat.lt_succ_self i)) (inj hi.le hi he))
        (confinedStep hi (bound i hi.le) deg).2.2
  let T := (range L).filter fun i => w i % 2 = m % 2
  have hT : K ≤ T.card := manyParity w m K alt
  have ltL {i : ℕ} (hi : i ∈ T) : i < L := mem_range.mp (mem_filter.mp hi).1
  have hexc : (T.filter (fun i => w i ∈ E)).card ≤ E.card := by
    apply card_le_card_of_injOn w
    · exact fun _ hi => (mem_filter.mp hi).2
    · exact fun _ hi _ hj => inj (ltL (mem_filter.mp hi).1).le (ltL (mem_filter.mp hj).1).le
  have hrest : (T.filter (fun i => w i ∉ E)).card ≤ (Icc 1 B).card := by
    apply card_le_card_of_injOn (fun i => w (i+1))
    · intro i hi
      obtain ⟨ht, he⟩ := mem_filter.mp hi
      have hl := ltL ht
      exact mem_Icc.mpr ⟨pos _ hl, low i hl (mem_filter.mp ht).2 he⟩
    · intro i hi j hj he
      exact Nat.succ.inj (inj (ltL (mem_filter.mp hi).1) (ltL (mem_filter.mp hj).1) he)
  rw [Nat.card_Icc] at hrest
  have hh := card_filter_add_card_filter_not (s := T) (fun i => w i ∈ E)
  unfold K at hT
  omega

/-- A finite certificate for a deadline, independent of the unknown
future of the walk. E lists exceptional rows, and B bounds the middle
vertices of the paths. At most B ordinary rows can use small successors. -/
lemma deadline (m N B R : ℕ) (hm : 0 < m) (hN : 1 ≤ N)
    (deg : ∀ x ∈ Icc 1 N, ∃ S : Finset ℕ, 2*(B+R+1) < S.card ∧
      ∀ y ∈ S, y ∈ Icc 1 N ∧ P x y)
    (E : Finset ℕ) (hE : E.card ≤ R)
    (good : ∀ x ∈ Icc 1 N, x % 2 = m % 2 → x ∉ E →
      ∃ S : Finset ℕ, m ≤ S.card ∧ ∀ y ∈ S,
        y ∈ Icc 1 B ∧ y ≠ x ∧ P x y ∧ P y m) :
    m ∈ terms (2*(B+R+1)) := by
  by_contra hmiss
  apply largeSuccessor m N B R hN deg E hE
  intro i hi he hn
  have habs : m ∉ terms i := by
    intro h
    obtain ⟨j, hj, rfl⟩ := mem_terms_has_index h
    exact hmiss (head_mem_of_le (hj.trans hi.le))
  apply forceSmall hm habs
  · exact fun j hj => (mem_Icc.mp (confined hN deg j (hj.trans hi.le))).1
  · intro j hj
    exact (confinedStep (hj.trans hi) (confined hN deg j (by omega)) deg).2.1
  · exact good _ (confined hN deg i hi.le) he hn

/-- Uniform lower bound on the number of concatenation primes generated
by a row on the integers from 1 through t cubed. -/
def H1 : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ x ∈ Icc 1 (t^3), ∃ S : Finset ℕ, 2*(t^2+t^2+1) < S.card ∧
      ∀ y ∈ S, y ∈ Icc 1 (t^3) ∧ P x y

/-- Given a fixed target and a fixed forbidden set of fewer than m
vertices, require one two-edge path for all but t squared rows of the
target parity. The scale can depend on the forbidden set. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ F : Finset ℕ, F.card < m →
    ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    ∃ E : Finset ℕ, E.card ≤ t^2 ∧
      ∀ x ∈ Icc 1 (t^3), x % 2 = m % 2 → x ∉ E →
        ∃ y ∈ Icc 1 (t^2), y ∉ F ∧ y ≠ x ∧ y ≠ m ∧ P x y ∧ P y m

lemma freshOfDegree (hd : H1) :
    ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k := by
  obtain ⟨t₀, hg⟩ := hd
  intro k
  let t := t₀+k+1
  have ht : t₀ ≤ t := by unfold t; omega
  have hp : 1 ≤ t^3 := Nat.one_le_pow 3 t (by unfold t; omega)
  have hk : k < 2*(t^2+t^2+1) := by
    have hh : t ≤ t^2 := by nlinarith
    unfold t at *
    omega
  have hi := confinedStep hk (confined hp (hg t ht) k hk.le) (hg t ht)
  exact ⟨(mem_Icc.mp hi.1).1, hi.2.1⟩

/-- The forbidden set in H2 can be fixed before choosing the scale.
Indeed, all visited predecessors of an omitted m are in a single finite
prefix, since every one spends a different positive successor below m. -/
lemma finiteObstruction (m : ℕ) (hm : 0 < m)
    (f : ∀ i : ℕ, 0 < next (terms i) ∧ next (terms i) ∉ terms i)
    (absent : ∀ i, m ∉ terms i) :
    ∃ F : Finset ℕ, F.card < m ∧ ∀ i y, y ∈ terms i → P y m → y ∈ F := by
  classical
  let w := fun j => (terms (j+1)).headD 0
  have inj : Function.Injective w := by
    intro i j he
    exact Nat.succ.inj (localInjective (L := i+j+2) (fun k _ => (f k).2)
      (by omega) (by omega) he)
  obtain ⟨b, hb⟩ := ((Set.finite_Ico 1 m).preimage inj.injOn).bddAbove
  let F := (terms b).toFinset.filter fun y => P y m
  refine ⟨F, ?_, ?_⟩
  · apply scarce hm (absent (b+1)) _ (fun j _ => (f j).2)
    · intro y hy
      obtain ⟨hin, hp⟩ := mem_filter.mp hy
      obtain ⟨j, hj, he⟩ := mem_terms_has_index (List.mem_toFinset.mp hin)
      exact ⟨hp, j, Nat.lt_succ_of_le hj, he⟩
    · intro j _
      cases j with
      | zero => exact Nat.zero_lt_one
      | succ j => exact (f j).1
  · intro i y hy hp
    obtain ⟨j, _, rfl⟩ := mem_terms_has_index hy
    have hl : w j ≤ m := greedy hm (absent j) hp
    have hne : w j ≠ m := fun h => absent (j+1) (h ▸ head_mem (j+1))
    have hj : j ≤ b := hb (show j ∈ w ⁻¹' Set.Ico 1 m from ⟨(f j).1, lt_of_le_of_ne hl hne⟩)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (head_mem_of_le hj), hp⟩

lemma covered (hd : H1) (hp : H2) : ∀ m : ℕ, 0 < m → ∃ k : ℕ, m ∈ terms k := by
  intro m hm
  by_contra h
  push Not at h
  obtain ⟨F, hc, hf⟩ := finiteObstruction m hm (freshOfDegree hd) h
  obtain ⟨t₀, hg⟩ := hd
  obtain ⟨t, ht, E, hE, hpath⟩ := hp m hm F hc (t₀+1)
  have hN : 1 ≤ t^3 := Nat.one_le_pow _ _ (by omega)
  have deg := hg t (by omega)
  apply largeSuccessor m (t^3) (t^2) (t^2) hN deg E hE
  intro i hi he hn
  obtain ⟨y, hy, hF, _, _, hxy, hym⟩ := hpath _ (confined hN deg i hi.le) he hn
  exact (greedy (mem_Icc.mp hy).1 (fun hy' => hF (hf i y hy' hym)) hxy).trans (mem_Icc.mp hy).2


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275603.main := by
  intro hd hp
  have f := freshOfDegree hd
  have cover := covered hd hp
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 0 < a n
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [a_succ]
    cases i with
    | zero => exact Nat.zero_lt_one
    | succ i => exact (f i).1
  · intro m hm n hn heq
    change 1 ≤ m at hm
    change 1 ≤ n at hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [a_succ, a_succ] at heq
    exact congrArg Nat.succ (localInjective (L := i+j) (fun k _ => (f k).2)
      (by omega) (by omega) heq)
  · intro m hm
    change 0 < m at hm
    obtain ⟨k, hk⟩ := cover m hm
    obtain ⟨j, hj, rfl⟩ := mem_terms_has_index hk
    exact ⟨j+1, Nat.succ_pos j, a_succ j⟩

end OMA.R_oeis_a275603_R2
