import OMAReductions.R_oeis_a116909_R1

-- Step oeis-a116909.R1.H1
-- Credit: @charlesbreeze
-- Credit: @Dugongue for the OEIS statement.
-- Source: https://oeis.org/A116909
-- Credit: @thatoneguy006 for the indexed reduction and reference to Hughes.
-- Source: https://lefttosolve.com/r/187868
-- Credit: Tyler B. Hughes for Theorem 4.4 and Helper Claims 2.1 to 2.3.
-- Source: https://hexagonmath.org/pdf/2612.05445v1
-- GPT-6 wrote this proof using the argument below.

/- Suppose every output of three has a short terminal cube. At larger outputs
   the whole last block of a fourth power consists of letters at least three.
   Stepping back one *minimal cube* period therefore stays in the run. The
   monotonicity of minimal cube periods bounds them throughout the run.
   A long run would force a long chain of equal periods, hence a power with
   exponent greater than the alphabet bound. Thus a fixed window suffices
   for every output above two. Repeated windows then force periodicity. -/

namespace CurlingRecords

open OMA.S_oeis_a116909

private def Rep (w : ℕ → ℕ) (n p b : ℕ) : Prop :=
  0 < p ∧ b * p + p ≤ n ∧
    ∀ i : ℕ, 0 < i → i ≤ b * p → w (n - i) = w (n - (i + p))

private def Rule (w : ℕ → ℕ) (n : ℕ) : Prop :=
  (∃ p, Rep w n p (w n - 1)) ∧ ∀ p b, Rep w n p b → b < w n

private lemma toRep {w : ℕ → ℕ} {n k : ℕ}
    (h : HasTailRepeat ((List.range n).map w) (k + 1)) : ∃ p, Rep w n p k := by
  obtain ⟨a, y, hy, e⟩ := h
  have hlen : n = a.length + (k * y.length + y.length) := by
    simpa [Nat.succ_mul] using congrArg List.length e
  refine ⟨y.length, List.length_pos_of_ne_nil hy, by omega, fun i hi hik => ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hik
  have get (t : ℕ) (ht : t < n) : (a ++ (List.replicate (k + 1) y).flatten)[t]? = some (w t) := by
    rw [← e]; simp [ht]
  have h1 := get (a.length + (y.length + j)) (by omega)
  have h2 := get (a.length + j) (by omega)
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1 h2
  rw [List.replicate_succ, List.flatten_cons, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left] at h1
  rw [List.replicate_succ', List.flatten_concat, List.getElem?_append_left (by simp; omega)] at h2
  convert Option.some.inj (h1.symm.trans h2) using 2 <;> omega

private lemma fromRep {w : ℕ → ℕ} {n p b : ℕ} (r : Rep w n p b) :
    HasTailRepeat ((List.range n).map w) (b + 1) := by
  obtain ⟨hp, hfit, he⟩ := r
  obtain ⟨d, rfl⟩ : ∃ d, n = d + (b + 1) * p := ⟨n - (b + 1) * p, by rw [Nat.succ_mul]; omega⟩
  let f i := w (d + i)
  have key (j : ℕ) (hj : j ≤ b + 1) :
      (List.range (j * p)).map f = (List.replicate j ((List.range p).map f)).flatten := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih (by omega), Nat.succ_mul, Nat.add_comm,
        List.range_add, List.map_append, List.map_map]
      refine congrArg _ (List.map_congr_left fun x hx => ?_)
      rw [List.mem_range] at hx
      have := Nat.mul_le_mul_right p (Nat.le_of_succ_le_succ hj)
      have e := he (b * p - x) (by omega) (by omega)
      rw [Nat.succ_mul] at e
      show w (d + (p + x)) = w (d + x)
      convert e using 2 <;> omega
  refine ⟨(List.range d).map w, (List.range p).map f, by simp; omega, ?_⟩
  rw [List.range_add, List.map_append, List.map_map, ← key _ le_rfl]
  rfl

private lemma curl_rule {w : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (hc : w n = curlingNumber ((List.range n).map w)) : 1 ≤ w n ∧ Rule w n := by
  have hl : (List.range n).map w ≠ [] := by simp; omega
  have hb : BddAbove {k | HasTailRepeat ((List.range n).map w) k} := by
    refine ⟨n, fun k ⟨a, y, hy, e⟩ => ?_⟩
    have := Nat.le_mul_of_pos_right k (List.length_pos_of_ne_nil hy)
    have := congrArg List.length e
    simp at this; omega
  have one : HasTailRepeat ((List.range n).map w) 1 := ⟨[], _, hl, by simp⟩
  have pos : 1 ≤ w n := by rw [hc]; exact le_csSup hb one
  refine ⟨pos, toRep ?_, fun p b r => by rw [hc]; exact le_csSup hb (fromRep r)⟩
  rw [Nat.sub_add_cancel pos, hc]
  exact Nat.sSup_mem ⟨1, one⟩ hb

private noncomputable def word (L : List ℕ) (i : ℕ) : ℕ :=
  L.getD i (curlingNumber (curlingStep^[i - L.length] L))

private lemma output (L : List ℕ) (j : ℕ) :
    word L (L.length + j) = curlingNumber (curlingStep^[j] L) := by
  simp [word]

private lemma stages (L : List ℕ) (j : ℕ) :
    curlingStep^[j] L = (List.range (L.length + j)).map (word L) := by
  induction j with
  | zero => exact List.ext_getElem (by simp) fun i h _ => by simp [word, show i < L.length from h]
  | succ j ih =>
    rw [Function.iterate_succ_apply', curlingStep, ← Nat.add_assoc, List.range_succ,
      List.map_append, List.map_singleton, output, ← ih]

private lemma rules {L : List ℕ} (hl : L ≠ []) (i : ℕ) (hi : L.length ≤ i) :
    1 ≤ word L i ∧ Rule (word L) i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have := List.length_pos_of_ne_nil hl
  exact curl_rule (by omega) (by rw [output, ← stages])

private lemma weaken {w : ℕ → ℕ} {n p b c : ℕ} (r : Rep w n p b) (h : c ≤ b) :
    Rep w n p c := by
  have h' := Nat.mul_le_mul_right p h
  exact ⟨r.1, (Nat.add_le_add_right h' _).trans r.2.1,
    fun i hi hi' => r.2.2 i hi (hi'.trans h')⟩

-- Any position of the final block has one fewer full repetition before it.
private lemma prior {w : ℕ → ℕ} {n p b j : ℕ}
    (r : Rep w n p (b + 1)) (hj : j ≤ p) : Rep w (n - j) p b := by
  obtain ⟨hp, hf, hs⟩ := r
  rw [Nat.succ_mul] at hf hs
  refine ⟨hp, by omega, fun i hi hi' => ?_⟩
  simpa only [Nat.sub_sub, Nat.add_assoc] using hs (j + i) (by omega) (by omega)

private def Shortest (w : ℕ → ℕ) (i p : ℕ) : Prop :=
  Rep w i p 2 ∧ ∀ q, Rep w i q 2 → p ≤ q

private lemma shortest {w : ℕ → ℕ} {i : ℕ} (r : Rule w i) (h : 3 ≤ w i) :
    ∃ p, Shortest w i p := by
  obtain ⟨p, hp⟩ := r.1
  exact ⟨_, Nat.sInf_mem (s := {q | Rep w i q 2}) ⟨p, weaken hp (by omega)⟩, fun _ h => Nat.sInf_le h⟩

-- Hughes, Helper Claim 2.2. If the preceding period were shorter, either
-- it or the difference of the periods would give a shorter cube here.
private lemma monotone {w : ℕ → ℕ} {n p q : ℕ}
    (m : Shortest w n p) (r : Rep w (n - p) q 2) : p ≤ q := by
  by_contra! h
  obtain ⟨⟨hp, hf, hs⟩, minimal⟩ := m
  obtain ⟨hq, _, ht⟩ := r
  by_cases small : 3 * q ≤ 2 * p
  · refine h.not_ge (minimal q ⟨hq, by omega, fun i hi hi' => ?_⟩)
    rw [hs i hi (by omega), hs (i + q) (by omega) (by omega)]
    convert ht i hi hi' using 2 <;> omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
    refine absurd (minimal d ⟨by omega, by omega, fun i hi hi' => ?_⟩) (by omega)
    rw [hs i hi (by omega), hs (i + (q + d)) (by omega) (by omega),
      hs (i + d) (by omega) (by omega)]
    convert (ht (i + d) (by omega) (by omega)).symm using 2 <;> omega

-- If threes have short cubes, bound the shortest cube at every higher
-- output directly. Its predecessor is inside the last fourth-power block.
private lemma boundCube {w : ℕ → ℕ} {K P : ℕ}
    (rules' : ∀ i, K ≤ i → Rule w i)
    (atThree : ∀ i, K ≤ i → w i = 3 → ∃ p, p ≤ P ∧ Rep w i p 2)
    (hPK : K ≤ P) (i : ℕ) (hi : K ≤ i) (p : ℕ) (m : Shortest w i p) :
    p ≤ P := by
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    have rule := rules' i hi
    have ht : 2 < w i := rule.2 p 2 m.1
    by_cases eq : w i = 3
    · obtain ⟨q, le, hq⟩ := atThree i hi eq
      exact (m.2 q hq).trans le
    obtain ⟨q, hq⟩ := rule.1
    have h3 : Rep w i q 3 := weaken hq (by omega)
    have hle := m.2 q (weaken h3 (by decide))
    have hfit := h3.2.1
    by_cases late : K ≤ i - p
    · have r := rules' (i - p) late
      obtain ⟨u, hu⟩ := shortest r (r.2 q 2 (prior h3 hle))
      exact (monotone m hu.1).trans (ih _ (by have := m.1.1; omega) late u hu)
    · omega

private lemma extend {w : ℕ → ℕ} {n p b : ℕ} (now : Rep w n p 2)
    (before : Rep w (n - p) p b) : Rep w n p (b + 1) := by
  obtain ⟨hp, hf, hs⟩ := now
  obtain ⟨_, hl, he⟩ := before
  rw [Rep, Nat.succ_mul]
  refine ⟨hp, by omega, fun i hi hi' => ?_⟩
  by_cases early : i ≤ 2 * p
  · exact hs i hi early
  convert he (i - p) (by omega) (by omega) using 2 <;> omega

-- On a run of outputs at least three, every M*P more letters lower
-- the possible minimum period by at least one. Otherwise the same
-- minimum persists far enough backwards to yield an (M+1)-st power.
private lemma decay {w : ℕ → ℕ} {K M P : ℕ}
    (rules' : ∀ i, K ≤ i → Rule w i)
    (bound : ∀ i, K ≤ i → w i ≤ M)
    (period : ∀ i, K ≤ i → ∀ p, Shortest w i p → p ≤ P)
    (a : ℕ) (ha : K ≤ a) (f n : ℕ)
    (len : a + f * (M * P) ≤ n)
    (run : ∀ j, a ≤ j → j ≤ n → 3 ≤ w j)
    (p : ℕ) (m : Shortest w n p) : p + f ≤ P := by
  induction f generalizing n p with
  | zero => exact period n (by omega) p m
  | succ f ih =>
    by_contra! h
    rw [Nat.succ_mul] at len
    have hp := period n (by omega) p m
    have force (b i : ℕ) (hbi : a + f * (M * P) + b * P ≤ i)
        (hi : i ≤ n) (mi : Shortest w i p) : Rep w i p (b + 1) := by
      induction b generalizing i with
      | zero => exact weaken mi.1 (by decide)
      | succ b ib =>
        rw [Nat.succ_mul] at hbi
        have hsub : a + f * (M * P) + b * P ≤ i - p := by omega
        obtain ⟨r, hr⟩ := shortest (rules' (i - p) (by omega)) (run _ (by omega) (by omega))
        have := monotone mi hr.1
        have := ih (i - p) (by omega) (fun j hj hj' => run j hj (by omega)) r hr
        obtain rfl : r = p := by omega
        exact extend mi.1 (ib (i - r) hsub (by omega) hr)
    have := (rules' n (by omega)).2 p _ (force M n (by omega) le_rfl m)
    have := bound n (by omega)
    omega

private lemma localWitness {w : ℕ → ℕ} {K P M : ℕ}
    (rules' : ∀ i, K ≤ i → Rule w i)
    (bound : ∀ i, K ≤ i → w i ≤ M)
    (atThree : ∀ i, K ≤ i → w i = 3 → ∃ p, p ≤ P ∧ Rep w i p 2)
    (hPK : K ≤ P) :
    ∃ W : ℕ, ∀ n, K + W ≤ n → 3 ≤ w n →
      ∃ p, w n * p ≤ W ∧ Rep w n p (w n - 1) := by
  let D := (P + 1) * (M * P) + 1
  refine ⟨M * (D + P), fun n hn hn3 => ?_⟩
  have rule := rules' n (by omega)
  have hm := bound n (by omega)
  by_cases he : w n = 3
  · obtain ⟨p, hp, r⟩ := atThree n (by omega) he
    exact ⟨p, Nat.mul_le_mul hm (by omega), by rwa [he]⟩
  obtain ⟨p, r⟩ := rule.1
  have r3 : Rep w n p 3 := weaken r (by omega)
  refine ⟨p, Nat.mul_le_mul hm ?_, r⟩
  by_contra! h
  have hD : D ≤ M * (D + P) :=
    le_trans (Nat.le_add_right _ P) (Nat.le_mul_of_pos_left _ (by omega))
  have run : ∀ j, n - D ≤ j → j ≤ n → 3 ≤ w j := fun j hj hj' =>
    (rules' j (by omega)).2 p 2 (Nat.sub_sub_self hj' ▸ prior r3 (by omega))
  obtain ⟨s, hs⟩ := shortest rule hn3
  have := decay rules' bound (boundCube rules' atThree hPK) (n - D)
    (by omega) (P + 1) n (by unfold D at *; omega) run s hs
  omega

private lemma transfer {w : ℕ → ℕ} {K W n m : ℕ}
    (rules' : ∀ i, K ≤ i → Rule w i)
    (low : ∀ i, K ≤ i → 2 ≤ w i)
    (loc : ∀ i, K + W ≤ i → 3 ≤ w i →
      ∃ p, w i * p ≤ W ∧ Rep w i p (w i - 1))
    (hn : K + W ≤ n) (hm : K + W ≤ m)
    (eq : ∀ j, 0 < j → j ≤ W → w (n - j) = w (m - j)) : w n ≤ w m := by
  by_cases hi : 3 ≤ w n
  · obtain ⟨p, hp, hpos, hlen, hcop⟩ := loc n hn hi
    have e : (w n - 1) * p + p = w n * p := by rw [← Nat.succ_mul]; congr 1; omega
    have r : Rep w m p (w n - 1) := ⟨hpos, by omega, fun j hj hj' => by
      rw [← eq j hj (by omega), ← eq (j + p) (by omega) (by omega)]
      exact hcop j hj hj'⟩
    have := (rules' m (by omega)).2 _ _ r
    omega
  have := low m (by omega)
  omega

private lemma finiteWindow {w : ℕ → ℕ} {K W M : ℕ}
    (rules' : ∀ i, K ≤ i → Rule w i)
    (low : ∀ i, K ≤ i → 2 ≤ w i)
    (bound : ∀ i, K ≤ i → w i ≤ M)
    (loc : ∀ i, K + W ≤ i → 3 ≤ w i →
      ∃ p, w i * p ≤ W ∧ Rep w i p (w i - 1)) : False := by
  let window : ℕ → Fin W → Fin (M + 1) :=
    fun i j => ⟨w (K + i + j.val), Nat.lt_succ_of_le (bound _ (by omega))⟩
  obtain ⟨a, b, lt, same⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := window)
    fun _ => Set.mem_univ _
  have per (t : ℕ) : w (K + a + t) = w (K + b + t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases near : t < W
      · exact congrArg Fin.val (congrFun same ⟨t, near⟩)
      have ex (j : ℕ) (hj : 0 < j) (hj' : j ≤ W) :
          w (K + a + t - j) = w (K + b + t - j) := by
        rw [show K + a + t - j = K + a + (t - j) by omega,
          show K + b + t - j = K + b + (t - j) by omega]
        exact ih (t - j) (by omega)
      exact le_antisymm
        (transfer rules' low loc (by omega) (by omega) ex)
        (transfer rules' low loc (by omega) (by omega) fun j hj hj' => (ex j hj hj').symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have r : Rep w (K + (a + d + 1) + M * (d + 1)) (d + 1) M :=
    ⟨by omega, by omega, fun i hi hi' => by
      convert (per (M * (d + 1) - i)).symm using 2 <;> omega⟩
  exact (bound _ (by omega)).not_gt ((rules' _ (by omega)).2 _ M r)

-- The bound changes only in the terminating case, where the last
-- pre-termination output may introduce a value absent from the seed.
private lemma guardedBound {w : ℕ → ℕ} {K : ℕ}
    (positive : ∀ i, K ≤ i → 1 ≤ w i)
    (rules' : ∀ i, K ≤ i → Rule w i) :
    ∃ M, 2 ≤ M ∧ ∀ i, K ≤ i → (∀ j, K ≤ j → j ≤ i → w j ≠ 1) → w i ≤ M := by
  by_cases done : ∃ n, K ≤ n ∧ w n = 1
  · obtain ⟨n, hn, h⟩ := done
    refine ⟨n + 2, by omega, fun i hi guard => ?_⟩
    have lt : i < n := lt_of_not_ge fun le => guard n hn le h
    obtain ⟨p, hp, hf, _⟩ := (rules' i hi).1
    have := Nat.le_mul_of_pos_right (w i - 1) hp
    omega
  refine ⟨(Finset.range K).sup w + 2, by omega,
    fun i _ _ => Nat.strong_induction_on i fun i ih => ?_⟩
  by_cases small : i < K
  · have := Finset.le_sup (f := w) (Finset.mem_range.mpr small)
    omega
  have hk : K ≤ i + 1 := by omega
  have : w (i + 1) ≠ 1 := fun e => done ⟨i + 1, hk, e⟩
  have := positive _ hk
  obtain ⟨p, r⟩ := (rules' _ hk).1
  obtain ⟨hp, hfit, hs⟩ := weaken r (show 1 ≤ w (i + 1) - 1 by omega)
  rw [one_mul] at hfit hs
  have e := hs 1 (by decide) hp
  rw [Nat.add_sub_cancel, Nat.add_comm 1, Nat.add_sub_add_right] at e
  exact e ▸ ih _ (by omega)

private lemma deadline {w : ℕ → ℕ} {K M : ℕ}
    (positive : ∀ i, K ≤ i → 1 ≤ w i)
    (rules' : ∀ i, K ≤ i → Rule w i)
    (ub : ∀ i, K ≤ i → (∀ j, K ≤ j → j ≤ i → w j ≠ 1) → w i ≤ M)
    (B : ℕ) : ∃ n, K ≤ n ∧ ((∀ j, K ≤ j → j ≤ n → w j ≠ 1) →
        w n = 3 ∧ ∀ p, Rep w n p 2 → B < p) := by
  by_contra bad
  have never (n : ℕ) (hn : K ≤ n) : w n ≠ 1 :=
    fun e => bad ⟨n, hn, fun guard => (guard n hn le_rfl e).elim⟩
  have lo (i : ℕ) (hi : K ≤ i) : 2 ≤ w i := by
    have := never i hi
    have := positive i hi
    omega
  have bound (i : ℕ) (hi : K ≤ i) : w i ≤ M := ub i hi fun j hj _ => never j hj
  have short (i : ℕ) (hi : K ≤ i) (eq : w i = 3) :
      ∃ p, p ≤ B + K ∧ Rep w i p 2 := by
    by_contra none
    exact bad ⟨i, hi, fun _ => ⟨eq, fun p h => lt_of_not_ge fun le => none ⟨p, by omega, h⟩⟩⟩
  obtain ⟨W, hw⟩ := localWitness rules' bound short (by omega)
  exact finiteWindow rules' lo bound hw

end CurlingRecords

open CurlingRecords in
theorem OMA.solution : OMA.R_oeis_a116909_R1.H1 := by
  intro R spec L hl
  obtain rfl : R = CurlingRecords.Rep := by
    funext w n p b
    exact propext (spec w n p b)
  have hp := fun i hi => (rules hl i hi).1
  have hr := fun i hi => (rules hl i hi).2
  obtain ⟨M, hM, hu⟩ := guardedBound hp hr
  refine ⟨word L, M, hM, output L, fun i hi guard => ⟨?_, hu i hi guard, hr i hi⟩,
    deadline hp hr hu⟩
  have := hp i hi
  have := guard i hi le_rfl
  omega
