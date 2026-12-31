import OMAStatements.S_oeis_a359737
import Mathlib

-- Reduction oeis-a359737.R2 of A359737 (Fibonacci distance digit sequence)
-- Credit: @thatoneguy006
-- OEIS source by M. F. Hasler and Eric Angelini, statement by Sudharsan Rajendiran.
-- The preliminary lemmas and extension argument below adapt @huynd2210's
-- PR 306711 (R1), which credits @anywheredoor's notes 864930 through 864944.
-- See @Ho2ru's notes 2680619 and 2680918 on first occurrences and alignment,
-- and @Loungeless's queue experiments. The marks here use only visible digits
-- through a fresh distance and the prices of its proper prefixes.

namespace OMA.R_oeis_a359737_R2
open OMA.S_oeis_a359737
open scoped Classical

/-- There are arbitrarily many certified fresh distance prefixes.
The list w records digits already visible just after the prefix. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsLexEarliest f →
  let D (i : ℕ) := fibDist (f i)
  let mark (w : List ℕ) (n : ℕ) : Prop :=
    ∃ d y : ℕ, 0 < d ∧ fibDist y = d ∧ y < 10*d ∧ (∀ i < n, D i ≠ d) ∧
      ((str D n ++ digs d) ++ w <+: str f n) ∧
      ∀ x < y, fibDist x ≠ d → digs (fibDist x) <+: digs d → ∃ i < n, f i = x
  let M (w : List ℕ) (N : ℕ) := ((Finset.range N).filter (mark w)).card
  ∀ A : ℕ, ∃ N : ℕ, A < M [] N

/-- At any node of the decimal continuation tree the count is controlled
by each child count plus one. No uniform constant across nodes is required. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsLexEarliest f →
  let D (i : ℕ) := fibDist (f i)
  let mark (w : List ℕ) (n : ℕ) : Prop :=
    ∃ d y : ℕ, 0 < d ∧ fibDist y = d ∧ y < 10*d ∧ (∀ i < n, D i ≠ d) ∧
      ((str D n ++ digs d) ++ w <+: str f n) ∧
      ∀ x < y, fibDist x ≠ d → digs (fibDist x) <+: digs d → ∃ i < n, f i = x
  let M (w : List ℕ) (N : ℕ) := ((Finset.range N).filter (mark w)).card
  ∀ w : List ℕ, (∀ a ∈ w, a < 10) → ∀ a : ℕ, a < 10 →
    ∃ K : ℕ, ∀ N : ℕ, M w N ≤ K * (1 + M (w ++ [a]) N)

lemma str_succ (f : ℕ → ℕ) (n : ℕ) :
    str f (n+1) = str f n ++ digs (f n) := by
  simp [str, List.range_succ]

private theorem fibDist_min (m k : ℕ) :
    fibDist m ≤ ((Nat.fib k : ℤ) - (m : ℤ)).natAbs :=
  @Nat.sInf_le ({t | ∃ k : ℕ, ((Nat.fib k : ℤ) - (m : ℤ)).natAbs = t} : Set ℕ) _ ⟨k, rfl⟩

theorem fibDist_attains (m : ℕ) :
    ∃ k : ℕ, ((Nat.fib k : ℤ) - (m : ℤ)).natAbs = fibDist m :=
  @Nat.sInf_mem ({t | ∃ k : ℕ, ((Nat.fib k : ℤ) - (m : ℤ)).natAbs = t} : Set ℕ) ⟨_, 0, rfl⟩

theorem fibDist_le_self (m : ℕ) : fibDist m ≤ m := by
  simpa using fibDist_min m 0

theorem fibDist_lt_self {m : ℕ} (hm : 0 < m) : fibDist m < m := by
  have h := fibDist_min m 1
  rw [Nat.fib_one, Int.natAbs_natCast_sub_natCast_of_le hm] at h
  omega

theorem fibDist_at_fib_plus (k t : ℕ) (ht : 2*t ≤ Nat.fib k) :
    fibDist (Nat.fib (k+1)+t) = t := by
  let x := Nat.fib (k+1)+t
  have hF : Nat.fib (k+1) ≤ x := by dsimp [x]; omega
  change fibDist x = t
  refine le_antisymm ?_ ?_
  · have h := fibDist_min x (k+1)
    rw [Int.natAbs_natCast_sub_natCast_of_le hF] at h
    exact h.trans (by dsimp [x]; omega)
  · obtain ⟨j, hj⟩ := fibDist_attains x
    by_cases hlow : j ≤ k+1
    · have hh := Nat.fib_mono hlow
      rw [Int.natAbs_natCast_sub_natCast_of_le (hh.trans hF)] at hj
      dsimp [x] at *
      omega
    · have hh := Nat.fib_mono (show k+2 ≤ j by omega)
      rw [Nat.fib_add_two] at hh
      have hxj : x ≤ Nat.fib j := by
        dsimp [x]
        omega
      rw [Int.natAbs_natCast_sub_natCast_of_ge hxj] at hj
      dsimp [x] at *
      omega

theorem fibDist_fiber_unbounded (t B : ℕ) : ∃ m > B, fibDist m = t := by
  let k := B + 2*t + 6
  have hk : k ≤ Nat.fib k := Nat.le_fib_self (by dsimp [k]; omega)
  have hmono := Nat.fib_mono (Nat.le_succ k)
  exact ⟨Nat.fib (k+1)+t, by dsimp [k] at *; omega,
    fibDist_at_fib_plus k t (by dsimp [k] at *; omega)⟩

theorem fibDist_twelve : fibDist 12 = 1 := by
  have hle := fibDist_min 12 7
  rw [show Nat.fib 7 = 13 by decide, Int.natAbs_natCast_sub_natCast_of_ge (by decide)] at hle
  have hne : fibDist 12 ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := fibDist_attains 12
    have he : (Nat.fib j : ℤ) = 12 := by
      rw [h, Int.natAbs_eq_zero] at hj
      omega
    have hnat : Nat.fib j = 12 := by exact_mod_cast he
    by_cases hj6 : j ≤ 6
    · have hm := Nat.fib_mono hj6
      rw [hnat, show Nat.fib 6 = 8 by decide] at hm
      omega
    · have hm := Nat.fib_mono (show 7 ≤ j by omega)
      rw [hnat, show Nat.fib 7 = 13 by decide] at hm
      omega
  omega

theorem digs_nonempty (m : ℕ) : digs m ≠ [] := by
  by_cases hm : m = 0
  · simp [digs, hm]
  · simp [digs, hm, Nat.digits_eq_nil_iff_eq_zero]

theorem digs_positive_length (m : ℕ) : 0 < (digs m).length :=
  List.length_pos_iff.mpr (digs_nonempty m)

theorem digs_lt_ten {m d : ℕ} (hd : d ∈ digs m) : d < 10 := by
  by_cases hm : m = 0
  · simp [digs, hm] at hd
    omega
  · exact Nat.digits_lt_base (by decide) (by simpa [digs, hm] using hd)

theorem digs_single {m : ℕ} (hm : m < 10) : digs m = [m] := by
  by_cases hz : m = 0
  · simp [digs, hz]
  · simp [digs, hz, Nat.digits_of_lt 10 m hz hm]

theorem digs_mono_length {a b : ℕ} (hab : a ≤ b) :
    (digs a).length ≤ (digs b).length := by
  by_cases ha : a = 0
  · simpa [digs, ha] using Nat.succ_le_of_lt (digs_positive_length b)
  · have hb : b ≠ 0 := by omega
    simpa [digs, ha, hb] using Nat.le_length_digits_le 10 a b hab

theorem digs_injective : Function.Injective digs := by
  have hdecode (n : ℕ) : Nat.ofDigits 10 (digs n).reverse = n := by
    by_cases hn : n = 0
    · simp [digs, hn]
    · simp [digs, hn, Nat.ofDigits_digits]
  intro a b h
  rw [← hdecode a, ← hdecode b, h]

/- Prefix comparability with the current input, and the local greedy bound.
Adapted from the construction in R1, stopping before the recurrence argument. -/
set_option maxHeartbeats 3200000 in
lemma scan : ∀ {f : ℕ → ℕ}, IsLexEarliest f →
    (∀ n, str (fun i => fibDist (f i)) n <+: str f n) ∧
    ∀ n x, (∀ i < n, f i ≠ x) →
      str (fun i => fibDist (f i)) n ++ digs (fibDist x) <+: str f n → f n ≤ x := by
  let leftWord (p : List ℕ) : List ℕ := p.flatMap digs

  let rightWord (p : List ℕ) : List ℕ :=
    p.flatMap fun x => digs (fibDist x)

  let buffer (p : List ℕ) : List ℕ :=
    (leftWord p).drop (rightWord p).length

  let inputs (f : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map f

  let Good (p : List ℕ) : Prop := p.Nodup ∧ rightWord p <+: leftWord p

  have left_word_inputs (f : ℕ → ℕ) (n : ℕ) : leftWord (inputs f n) = str f n := by
    simp [leftWord, inputs, str, List.flatMap_map]

  have right_word_inputs (f : ℕ → ℕ) (n : ℕ) :
      rightWord (inputs f n) = str (fun i => fibDist (f i)) n := by
    simp [rightWord, inputs, str, List.flatMap_map]

  have inputs_succ (f : ℕ → ℕ) (n : ℕ) : inputs f (n+1) = inputs f n ++ [f n] := by
    simp [inputs, List.range_succ]

  have inputs_prefix (f : ℕ → ℕ) {n m : ℕ} (hnm : n ≤ m) :
      inputs f n <+: inputs f m := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => exact ih.trans (inputs_succ f m ▸ List.prefix_append _ _)

  have prefixes_compare {a b w : List ℕ} (ha : a <+: w) (hb : b <+: w)
      (h : a.length ≤ b.length) : a <+: b := by
    obtain ⟨tail, rfl⟩ := hb
    exact (List.isPrefix_append_of_length h).mp ha

  have right_word_le (p : List ℕ) : (rightWord p).length ≤ (leftWord p).length := by
    induction p with
    | nil => simp [rightWord, leftWord]
    | cons x p ih =>
      simp only [rightWord, leftWord, List.flatMap_cons, List.length_append] at ih ⊢
      exact Nat.add_le_add (digs_mono_length (fibDist_le_self x)) ih

  have right_word_min_length (p : List ℕ) : p.length ≤ (rightWord p).length := by
    induction p with
    | nil => simp [rightWord]
    | cons x p ih =>
      simp only [rightWord, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have := digs_positive_length (fibDist x)
      omega

  have good_of_prefix {p q : List ℕ} (hpq : p <+: q) (hq : Good q) : Good p := by
    refine ⟨hq.1.sublist hpq.sublist, ?_⟩
    exact prefixes_compare ((hpq.flatMap _).trans hq.2) (hpq.flatMap _) (right_word_le p)

  have valid_iff_all_good (f : ℕ → ℕ) :
      Valid f ↔ ∀ n, Good (inputs f n) := by
    constructor
    · rintro ⟨hinj, _, hb⟩ n
      refine ⟨List.Nodup.map hinj List.nodup_range, ?_⟩
      obtain ⟨m, hm⟩ := hb n
      rw [← right_word_inputs, ← left_word_inputs] at hm
      exact prefixes_compare (hm.trans ((inputs_prefix f (le_max_right n m)).flatMap digs))
        ((inputs_prefix f (le_max_left n m)).flatMap digs) (right_word_le _)
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        let n := max i j + 1
        have hi : i ∈ List.range n := List.mem_range.mpr (Nat.lt_succ_of_le (le_max_left i j))
        have hj : j ∈ List.range n := List.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j))
        exact List.inj_on_of_nodup_map (h n).1 hi hj hij
      · intro n
        let m := max n (leftWord (inputs f n)).length
        have hlen : (leftWord (inputs f n)).length ≤ (rightWord (inputs f m)).length :=
          (le_max_right _ _).trans ((by simp [inputs] : m ≤ (inputs f m).length).trans
            (right_word_min_length _))
        refine ⟨m, ?_⟩
        rw [← left_word_inputs, ← right_word_inputs]
        exact prefixes_compare ((inputs_prefix f (le_max_left _ _)).flatMap digs) (h m).2 hlen
      · intro n
        exact ⟨n, by simpa only [left_word_inputs, right_word_inputs] using (h n).2⟩

  have buffer_identity {p : List ℕ} (h : Good p) :
      leftWord p = rightWord p ++ buffer p :=
    List.prefix_append_drop h.2

  have good_append_iff {p : List ℕ} (h : Good p) (x : ℕ) :
      Good (p ++ [x]) ↔ x ∉ p ∧ digs (fibDist x) <+: buffer p ++ digs x := by
    unfold Good
    rw [show rightWord (p ++ [x]) = rightWord p ++ digs (fibDist x) by simp [rightWord]]
    rw [show leftWord (p ++ [x]) = leftWord p ++ digs x by simp [leftWord]]
    rw [buffer_identity h, List.append_assoc, List.prefix_append_right_inj]
    simp [List.nodup_append', h.1]

  have eq_zero_of_same_word {p : List ℕ} (h : rightWord p = leftWord p) :
      ∀ x ∈ p, x = 0 := by
    induction p with
    | nil => simp
    | cons x p ih =>
      change digs (fibDist x) ++ rightWord p = digs x ++ leftWord p at h
      have hw := congrArg List.length h
      simp only [List.length_append] at hw
      have hhead : (digs (fibDist x)).length ≤ (digs x).length :=
        digs_mono_length (fibDist_le_self x)
      have htail := right_word_le p
      have hlen : (digs (fibDist x)).length = (digs x).length := by omega
      have hh := congrArg (List.take (digs x).length) h
      rw [← hlen] at hh
      have hx : digs (fibDist x) = digs x := by
        simpa [List.take_append_of_le_length, hlen] using hh
      have hdist := digs_injective hx
      have hzero : x = 0 := by
        by_contra hz
        exact (Nat.ne_of_lt (fibDist_lt_self (Nat.pos_of_ne_zero hz))) hdist
      rw [hx] at h
      have ht := List.append_cancel_left h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hzero
      · exact ih ht y hy

  have buffer_nonempty_of_good_two {p : List ℕ} (h : Good p) (hlen : 2 ≤ p.length) :
      buffer p ≠ [] := by
    intro he
    have hz : rightWord p = leftWord p := by simpa [he] using (buffer_identity h).symm
    cases p with
    | nil => simp at hlen
    | cons x p =>
      cases p with
      | nil => simp at hlen
      | cons y q =>
        have hx : x = 0 := eq_zero_of_same_word hz x (by simp)
        have hy : y = 0 := eq_zero_of_same_word hz y (by simp)
        have hn := h.1
        simp [hx, hy] at hn

  have buffer_head_digit {p : List ℕ} (h : Good p) (hn : buffer p ≠ []) :
      (buffer p).headD 0 < 10 ∧ [(buffer p).headD 0] <+: buffer p := by
    cases hb : buffer p with
    | nil => exact (hn hb).elim
    | cons d ds =>
      have hmem : d ∈ leftWord p := by
        rw [buffer_identity h, hb]
        exact List.mem_append_right _ (by simp)
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hmem
      exact ⟨digs_lt_ten hx, ⟨ds, rfl⟩⟩

  have buffer_append_length {p : List ℕ} {x : ℕ} (h : Good p) (hx : Good (p ++ [x])) :
      (buffer (p ++ [x])).length + (digs (fibDist x)).length =
        (buffer p).length + (digs x).length := by
    have h₀ := congrArg List.length (buffer_identity h)
    have h₁ := congrArg List.length (buffer_identity hx)
    simp only [List.length_append] at h₀
    simp only [leftWord, rightWord, List.flatMap_append, List.flatMap_singleton, List.length_append] at h₁
    change (leftWord p).length + (digs x).length =
      (rightWord p).length + (digs (fibDist x)).length + (buffer (p ++ [x])).length at h₁
    omega

  have good_has_extension {p : List ℕ} (h : Good p) :
      ∃ x, Good (p ++ [x]) := by
    cases hb : buffer p with
    | nil =>
      refine ⟨12, (good_append_iff h _).mpr ⟨?_, ?_⟩⟩
      · have h' : rightWord p = leftWord p := by simpa [hb] using (buffer_identity h).symm
        exact fun hm => by have := eq_zero_of_same_word h' 12 hm; omega
      · rw [fibDist_twelve, digs_single (by decide : 1 < 10), hb]
        exact ⟨[2], by decide⟩
    | cons d ds =>
      have hd : d < 10 := by
        have hmem : d ∈ leftWord p := by
          rw [buffer_identity h, hb]
          exact List.mem_append_right _ (by simp)
        obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hmem
        exact digs_lt_ten hx
      obtain ⟨x, hx, hdist⟩ := fibDist_fiber_unbounded d p.sum
      refine ⟨x, (good_append_iff h _).mpr ⟨fun hm => (Nat.not_le_of_gt hx) ?_, ?_⟩⟩
      · exact List.le_sum_of_mem hm
      · rw [hdist, digs_single hd, hb]
        exact ⟨ds ++ digs x, rfl⟩

  let nextInput (p : List ℕ) : ℕ := sInf {x | Good (p ++ [x])}

  have nextInput_good {p : List ℕ} (h : Good p) : Good (p ++ [nextInput p]) :=
    @Nat.sInf_mem {x | Good (p ++ [x])} (good_has_extension h)

  let grow (p : List ℕ) (n : ℕ) : List ℕ :=
    Nat.rec (motive := fun _ => List ℕ) p (fun _ q => q ++ [nextInput q]) n
  have grow_succ (p : List ℕ) (n : ℕ) :
      grow p (n+1) = grow p n ++ [nextInput (grow p n)] := rfl
  have grow_length (p : List ℕ) (k : ℕ) : (grow p k).length = p.length+k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [grow_succ, ih, Nat.add_assoc]

  have grow_good {p : List ℕ} (hp : Good p) (k : ℕ) : Good (grow p k) := by
    induction k with
    | zero => exact hp
    | succ _ ih => exact nextInput_good ih

  have grow_prefix (p : List ℕ) {a b : ℕ} (h : a ≤ b) : grow p a <+: grow p b := by
    induction b, h using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact ih.trans (List.prefix_append (grow p b) _)

  let extend (p : List ℕ) (n : ℕ) : ℕ :=
    (grow p (n+1))[n]'(lt_of_lt_of_eq (by omega : n < p.length+(n+1)) (grow_length p (n+1)).symm)

  have extend_matches (p : List ℕ) (n i : ℕ) (hi : i < (grow p n).length) :
      extend p i = (grow p n)[i] := by
    unfold extend
    rcases le_total (i+1) n with h | h
    · exact (grow_prefix p h).getElem (lt_of_lt_of_eq (by omega : i < p.length+(i+1)) (grow_length p (i+1)).symm)
    · exact ((grow_prefix p h).getElem hi).symm

  have inputs_length (f : ℕ → ℕ) (n : ℕ) : (inputs f n).length = n := by
    simp [inputs]

  have inputs_get (f : ℕ → ℕ) {n i : ℕ} (hi : i < (inputs f n).length) :
      (inputs f n)[i] = f i := by simp [inputs]

  have inputs_extend (p : List ℕ) (n : ℕ) :
      inputs (extend p) (p.length+n) = grow p n := by
    refine List.ext_getElem (by rw [inputs_length, grow_length]) ?_
    intro i hi hg
    rw [inputs_get]
    exact extend_matches p n i hg

  have extend_valid {p : List ℕ} (hp : Good p) : Valid (extend p) := by
    refine (valid_iff_all_good _).mpr (fun n => ?_)
    have h := grow_good hp n
    rw [← inputs_extend p n] at h
    exact good_of_prefix (inputs_prefix _ (by omega)) h

  have good_extends_to_valid {p : List ℕ} (hp : Good p) :
      ∃ f, Valid f ∧ inputs f p.length = p := by
    refine ⟨extend p, extend_valid hp, ?_⟩
    exact inputs_extend p 0

  have lex_le_of_good_append {f : ℕ → ℕ} (hf : IsLexEarliest f) {n x : ℕ}
      (hx : Good (inputs f n ++ [x])) : f n ≤ x := by
    obtain ⟨g, hg, hpg⟩ := good_extends_to_valid hx
    simp only [List.length_append, inputs_length, List.length_singleton] at hpg
    have hprefix : inputs g n = inputs f n := by
      rw [inputs_succ] at hpg
      have ht := congrArg (List.take n) hpg
      simpa [List.take_append_of_le_length, inputs_length] using ht
    have htail : g n = x := by
      rw [inputs_succ, hprefix] at hpg
      simpa using List.append_cancel_left hpg
    rw [← htail]
    apply hf.2 g hg n
    intro i hi
    have hil : i < (inputs g n).length := by simpa [inputs_length] using hi
    have hir : i < (inputs f n).length := by simpa [inputs_length] using hi
    rw [← inputs_get g hil, ← inputs_get f hir]
    simp [hprefix]

  have lex_le_of_head_prefix {f : ℕ → ℕ} (hf : IsLexEarliest f) {n x : ℕ}
      (hx : x ∉ inputs f n) (hprefix : digs (fibDist x) <+: buffer (inputs f n)) :
      f n ≤ x := by
    exact lex_le_of_good_append hf ((good_append_iff
      ((valid_iff_all_good f).mp hf.1 n) x).mpr
      ⟨hx, hprefix.trans (List.prefix_append _ _)⟩)

  intro f hf
  have hg := (valid_iff_all_good f).mp hf.1
  constructor
  · intro n
    rw [← right_word_inputs, ← left_word_inputs]
    exact (hg n).2
  · intro n x hu hvisible
    apply lex_le_of_head_prefix hf
    · intro hx
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
      exact hu i (List.mem_range.mp hi) he
    · rw [← right_word_inputs, ← left_word_inputs, buffer_identity (hg n)] at hvisible
      exact (List.prefix_append_right_inj _).mp hvisible

lemma proper_digits {d e : ℕ} (h : digs d <+: digs e) (hne : e ≠ d) : 10 * d ≤ e := by
  have decode (n : ℕ) : Nat.ofDigits 10 (digs n).reverse = n := by
    by_cases hn : n = 0
    · simp [digs, hn]
    · simp [digs, hn, Nat.ofDigits_digits]
  obtain ⟨t, ht⟩ := h
  have htlen : 1 ≤ t.length := by
    cases t with
    | nil =>
      rw [List.append_nil] at ht
      exact (hne (digs_injective ht.symm)).elim
    | cons _ _ => simp
  have hpow : 10 ≤ 10 ^ t.length := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) htlen
  have he := decode e
  rw [← ht, List.reverse_append, Nat.ofDigits_append, List.length_reverse, decode] at he
  exact (Nat.mul_le_mul_right d hpow).trans (by omega)

lemma compare_prefix {a b w : List ℕ} (ha : a <+: w) (hb : b <+: w) :
    a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with h | h
  · obtain ⟨_, rfl⟩ := hb
    exact Or.inl ((List.isPrefix_append_of_length h).mp ha)
  · obtain ⟨_, rfl⟩ := ha
    exact Or.inr ((List.isPrefix_append_of_length h).mp hb)

/-- A certified prefix must be exactly the distance consumed at this step.
A longer distance costs at least ten times d. A shorter one is already spent. -/
lemma consume {f : ℕ → ℕ} (hf : IsLexEarliest f) {n d y : ℕ}
    (hy : fibDist y = d) (hcheap : y < 10*d)
    (hfresh : ∀ i < n, fibDist (f i) ≠ d)
    (hseen : str (fun i => fibDist (f i)) n ++ digs d <+: str f n)
    (hshort : ∀ x < y, fibDist x ≠ d → digs (fibDist x) <+: digs d → ∃ i < n, f i = x) :
    fibDist (f n) = d := by
  obtain ⟨prefixes, greedy⟩ := scan hf
  have hcost : f n ≤ y := greedy n y
    (fun i hi he => hfresh i hi (by rw [he, hy])) (by rw [hy]; exact hseen)
  have hp := prefixes (n+1)
  rw [str_succ] at hp
  have hseen' : str (fun i => fibDist (f i)) n ++ digs d <+: str f (n+1) := by
    rw [str_succ f]
    exact hseen.trans (List.prefix_append _ _)
  by_contra hne
  rcases compare_prefix hp hseen' with h | h
  · have hlt : f n < y := lt_of_le_of_ne hcost (fun h => hne (by rw [h, hy]))
    obtain ⟨i, hi, he⟩ := hshort (f n) hlt hne ((List.prefix_append_right_inj _).mp h)
    exact (Nat.ne_of_lt hi) (hf.1.1 he)
  · have hbig := proper_digits ((List.prefix_append_right_inj _).mp h) hne
    exact (not_lt_of_ge (hbig.trans ((fibDist_le_self _).trans hcost))) hcheap

lemma grow_counts (M : List ℕ → ℕ → ℕ)
    (root : ∀ A : ℕ, ∃ N, A < M [] N)
    (children : ∀ w : List ℕ, (∀ a ∈ w, a < 10) → ∀ a : ℕ, a < 10 →
      ∃ K : ℕ, ∀ N : ℕ, M w N ≤ K * (1 + M (w ++ [a]) N))
    (w : List ℕ) (hw : ∀ a ∈ w, a < 10) : ∀ A : ℕ, ∃ N, A < M w N := by
  induction w using List.reverseRecOn with
  | nil => exact root
  | append_singleton w a ih =>
    have hw' : ∀ b ∈ w, b < 10 := fun b hb => hw b (List.mem_append_left _ hb)
    obtain ⟨K, hK⟩ := children w hw' a (hw a (by simp))
    intro A
    obtain ⟨N, hN⟩ := ih hw' (K * (1 + A))
    refine ⟨N, ?_⟩
    by_contra! h
    exact (not_lt_of_ge ((hK N).trans (Nat.mul_le_mul_left K (by omega)))) hN

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359737.main := by
  intro root children f hf x
  let D (i : ℕ) := fibDist (f i)
  let mark (w : List ℕ) (n : ℕ) : Prop :=
    ∃ d y : ℕ, 0 < d ∧ fibDist y = d ∧ y < 10*d ∧ (∀ i < n, D i ≠ d) ∧
      ((str D n ++ digs d) ++ w <+: str f n) ∧
      ∀ x < y, fibDist x ≠ d → digs (fibDist x) <+: digs d → ∃ i < n, f i = x
  let M (w : List ℕ) (N : ℕ) := ((Finset.range N).filter (mark w)).card
  have many := grow_counts M (root f hf) (children f hf)
    (digs (fibDist x)) (fun _ ha => digs_lt_ten ha)
  by_contra missing
  obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hf.1.1.nat_tendsto_atTop (x+1)
  obtain ⟨N, hN⟩ := many B
  obtain ⟨n, hn, hm⟩ : ∃ n ≥ B, mark (digs (fibDist x)) n := by
    by_contra! h
    have hsub : (Finset.range N).filter (mark (digs (fibDist x))) ⊆ Finset.range B := by
      intro i hi
      exact Finset.mem_range.mpr (lt_of_not_ge fun hle => h i hle (Finset.mem_filter.mp hi).2)
    exact (not_lt_of_ge (by simpa [M] using Finset.card_le_card hsub :
      M (digs (fibDist x)) N ≤ B)) hN
  obtain ⟨d, y, _, hy, hc, hnew, hvis, hshort⟩ := hm
  have he : D n = d := consume hf hy hc hnew ((List.prefix_append _ _).trans hvis) hshort
  have hnext : str D (n+1) ++ digs (fibDist x) <+: str f (n+1) := by
    rw [str_succ D, he, str_succ f]
    exact hvis.trans (List.prefix_append _ _)
  have hle := (scan hf).2 (n+1) x (fun i _ h => missing ⟨i, h⟩) hnext
  exact Nat.not_succ_le_self x ((hB (n+1) (by omega)).trans hle)

end OMA.R_oeis_a359737_R2
