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

open OMA.S_oeis_a116909

namespace CurlingRecords

private def Rep (w : ℕ → ℕ) (n p b : ℕ) : Prop :=
  0 < p ∧ b * p + p ≤ n ∧
    ∀ i : ℕ, 0 < i → i ≤ b * p → w (n - i) = w (n - (i + p))

private def Rule (w : ℕ → ℕ) (n : ℕ) : Prop :=
  (∃ p, Rep w n p (w n - 1)) ∧ ∀ p b, Rep w n p b → b < w n

private def copies (l : List ℕ) (k : ℕ) := (List.replicate k l).flatten

private lemma copies_zero (l : List ℕ) : copies l 0 = [] := by simp [copies]

private lemma copies_succ (l : List ℕ) (k : ℕ) :
    copies l (k + 1) = copies l k ++ l := by
  simp [copies, List.replicate_succ']

private lemma copies_front (l : List ℕ) (k : ℕ) :
    copies l (k + 1) = l ++ copies l k := by
  rw [copies, List.replicate_succ, List.flatten_cons]
  rfl

private lemma size (l : List ℕ) (k : ℕ) : (copies l k).length = k * l.length := by
  induction k with
  | zero => simp [copies_zero]
  | succ k ih => rw [copies_succ, List.length_append, ih, Nat.succ_mul]

private def View (w : ℕ → ℕ) (l : List ℕ) : Prop :=
  ∀ i, i < l.length → l[i]? = some (w i)

private lemma view_prefix {w : ℕ → ℕ} {a b : List ℕ}
    (hv : View w (a ++ b)) : View w a := by
  intro i hi
  rw [← List.getElem?_append_left (l₂ := b) hi, hv]
  simp only [List.length_append]
  omega

private lemma toRep {w : ℕ → ℕ} {a l : List ℕ} {k : ℕ}
    (hv : View w (a ++ copies l (k + 1))) (hl : l ≠ []) :
    Rep w (a ++ copies l (k + 1)).length l.length k := by
  have h0 : 0 < l.length := List.length_pos_of_ne_nil hl
  have hlen : (a ++ copies l (k + 1)).length = a.length + k * l.length + l.length := by
    rw [List.length_append, size, Nat.succ_mul, Nat.add_assoc]
  rw [hlen]
  refine ⟨h0, by omega, ?_⟩
  intro i hi hik
  let j := a.length + k * l.length - i
  have e1 : a.length + k * l.length + l.length - i = l.length + j := by
    unfold j
    omega
  have e2 : a.length + k * l.length + l.length - (i + l.length) = j := by
    unfold j
    omega
  rw [e1, e2]
  have hja : a.length ≤ j := by unfold j; omega
  have hj : j < (a ++ copies l k).length := by
    rw [List.length_append, size]
    unfold j
    omega
  have hv1 := hv (l.length + j) (by rw [hlen]; omega)
  have hv2 := hv j (by rw [hlen]; omega)
  rw [copies_front, ← List.append_assoc, List.getElem?_append_right
    (by rw [List.length_append]; omega : (a ++ l).length ≤ l.length + j),
    List.length_append, show l.length + j - (a.length + l.length) = j - a.length by omega] at hv1
  rw [copies_succ, ← List.append_assoc, List.getElem?_append_left hj,
    List.getElem?_append_right hja] at hv2
  exact Option.some.inj (hv1.symm.trans hv2)

private lemma fromRep {w : ℕ → ℕ} {n p b : ℕ} {l : List ℕ}
    (hv : View w l) (len : l.length = n) (r : Rep w n p b) :
    HasTailRepeat l (b + 1) := by
  obtain ⟨hp, hfit, he⟩ := r
  let y := l.drop (n - p)
  have ly : y.length = p := by simp only [y, List.length_drop, len]; omega
  let d := n - (b * p + p)
  have expan (j : ℕ) (hj : j ≤ b + 1) :
      l.take (d + j * p) = l.take d ++ copies y j := by
    induction j with
    | zero => simp [copies_zero]
    | succ j ih =>
      have hbj : j * p ≤ b * p := Nat.mul_le_mul_right _ (by omega)
      have hsize : d + j * p + p ≤ n := by unfold d; omega
      rw [copies_succ, ← List.append_assoc, ← ih (by omega), Nat.succ_mul, ← Nat.add_assoc]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, ly, len]
        omega
      intro i hi hi'
      rw [List.length_take, len] at hi
      rw [List.getElem_take]
      by_cases hlt : i < d + j * p
      · rw [List.getElem_append_left (by simp only [List.length_take, len]; omega),
          List.getElem_take]
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      have heq (u : ℕ) (hu : u < n) : l[u]'(by omega) = w u := by
        have eq := hv u (by omega)
        rw [List.getElem?_eq_getElem (by omega : u < l.length)] at eq
        exact Option.some.inj eq
      have step (u : ℕ) (hdu : d ≤ u) (hup : u + p < n) : w u = w (u + p) := by
        have t := he (n - (u + p)) (by omega) (by unfold d at hdu; omega)
        rw [show n - (n - (u + p)) = u + p by omega,
          show n - (n - (u + p) + p) = u by omega] at t
        exact t.symm
      have moves (k : ℕ) (hk : i + k * p < n) : w i = w (i + k * p) := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.succ_mul, ← Nat.add_assoc] at hk ⊢
          exact (ihk (by omega)).trans (step _ (by omega) hk)
      have rem : j * p + (b - j) * p = b * p := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      have e : n - p + (i - (l.take (d + j * p)).length) = i + (b - j) * p := by
        rw [List.length_take, len]
        unfold d at *
        omega
      have endlt : i + (b - j) * p < n := by unfold d at *; omega
      dsimp only [y]
      rw [List.getElem_drop, heq _ (by omega), heq _ (by omega), e]
      exact moves _ endlt
  refine ⟨l.take d, y, by intro h; simp [h] at ly; omega, ?_⟩
  have final := expan (b + 1) le_rfl
  rw [Nat.succ_mul, show d + (b * p + p) = n by unfold d; omega,
    ← len, List.take_length] at final
  exact final

private lemma one {l : List ℕ} (hl : l ≠ []) : HasTailRepeat l 1 :=
  ⟨[], l, hl, by simp⟩

private lemma finiteExps (l : List ℕ) : BddAbove {k | HasTailRepeat l k} := by
  refine ⟨l.length, ?_⟩
  rintro k ⟨a,y,hy,rfl⟩
  change k ≤ (a ++ copies y k).length
  rw [List.length_append, size]
  exact le_trans (Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil hy)) (Nat.le_add_left _ _)

private lemma curl_rule {w : ℕ → ℕ} {l : List ℕ}
    (hl : l ≠ []) (hv : View w l) (hc : w l.length = curlingNumber l) :
    1 ≤ w l.length ∧ Rule w l.length := by
  have hb := finiteExps l
  have hn : {k | HasTailRepeat l k}.Nonempty := ⟨1, one hl⟩
  have pos : 1 ≤ w l.length := by
    rw [hc]
    exact le_csSup hb (one hl)
  refine ⟨pos, ?_, ?_⟩
  · have rep : HasTailRepeat l (w l.length - 1 + 1) := by
      rw [Nat.sub_add_cancel pos, hc]
      exact Nat.sSup_mem hn hb
    obtain ⟨a,y,hy,e⟩ := rep
    exact ⟨y.length, by
      generalize w l.length - 1 = k at e ⊢
      rw [e] at hv ⊢
      exact toRep hv hy⟩
  · intro p b r
    rw [hc]
    exact le_csSup hb (fromRep hv rfl r)

private noncomputable def word (L : List ℕ) (i : ℕ) : ℕ :=
  if h : i < L.length then L[i] else curlingNumber (curlingStep^[i - L.length] L)

private lemma output (L : List ℕ) (j : ℕ) :
    word L (L.length + j) = curlingNumber (curlingStep^[j] L) := by
  simp [word]

private lemma stages (L : List ℕ) (j : ℕ) :
    (curlingStep^[j] L).length = L.length + j ∧ View (word L) (curlingStep^[j] L) := by
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro i hi
    change i < L.length at hi
    simp [word, hi]
  | succ j ih =>
    rw [Function.iterate_succ_apply', curlingStep]
    constructor
    · simp only [List.length_append, ih.1, List.length_singleton, Nat.add_assoc]
    · intro i hi
      by_cases hi' : i < (curlingStep^[j] L).length
      · rw [List.getElem?_append_left hi', ih.2 i hi']
      rw [List.length_append, List.length_singleton] at hi
      rw [show i = (curlingStep^[j] L).length by omega, List.getElem?_append_right le_rfl,
          Nat.sub_self, ih.1, output]
      rfl

private lemma rules {L : List ℕ} (hl : L ≠ []) (i : ℕ) (hi : L.length ≤ i) :
    1 ≤ word L i ∧ Rule (word L) i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨len, hv⟩ := stages L j
  have hp := List.length_pos_of_ne_nil hl
  have h := curl_rule (w := word L) (l := curlingStep^[j] L)
    (List.length_pos_iff.mp (by omega)) hv (by rw [len, output])
  rwa [len] at h

private lemma weaken {w : ℕ → ℕ} {n p b c : ℕ} (r : Rep w n p b) (h : c ≤ b) :
    Rep w n p c := by
  have h' := Nat.mul_le_mul_right p h
  exact ⟨r.1, (Nat.add_le_add_right h' _).trans r.2.1,
    fun i hi hi' => r.2.2 i hi (hi'.trans h')⟩

private lemma cube {w : ℕ → ℕ} {i : ℕ} (r : Rule w i) (h : 3 ≤ w i) :
    ∃ p, Rep w i p 2 := by
  obtain ⟨p, hp⟩ := r.1
  exact ⟨p, weaken hp (by omega)⟩

-- Any position of the final block has one fewer full repetition before it.
private lemma prior {w : ℕ → ℕ} {n p b j : ℕ}
    (r : Rep w n p (b + 1)) (hj : j ≤ p) : Rep w (n - j) p b := by
  obtain ⟨hp, hf, hs⟩ := r
  rw [Nat.succ_mul] at hf hs
  refine ⟨hp, by omega, ?_⟩
  intro i hi hi'
  simpa only [Nat.sub_sub, Nat.add_assoc] using hs (j + i) (by omega) (by omega)

private def Shortest (w : ℕ → ℕ) (i p : ℕ) : Prop :=
  Rep w i p 2 ∧ ∀ q, Rep w i q 2 → p ≤ q

private lemma shortest {w : ℕ → ℕ} {i : ℕ} (r : Rule w i) (h : 3 ≤ w i) :
    ∃ p, Shortest w i p := by
  classical
  have he := cube r h
  exact ⟨Nat.find he, Nat.find_spec he, fun _ hr => Nat.find_min' he hr⟩

-- Hughes, Helper Claim 2.2. If the preceding period were shorter, either
-- it or the difference of the periods would give a shorter cube here.
private lemma monotone {w : ℕ → ℕ} {n p q : ℕ}
    (m : Shortest w n p) (r : Rep w (n - p) q 2) : p ≤ q := by
  by_contra! h
  obtain ⟨⟨hp, hf, hs⟩, minimal⟩ := m
  obtain ⟨hq, _, ht⟩ := r
  by_cases small : 3 * q ≤ 2 * p
  · apply h.not_ge
    apply minimal
    refine ⟨hq, by omega, ?_⟩
    intro i hi hi'
    rw [hs i hi (by omega), hs (i + q) (by omega) (by omega)]
    simpa only [Nat.sub_sub, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht i hi hi'
  · let d := p - q
    have hd : 0 < d ∧ d < p ∧ 3 * d < p := by unfold d; omega
    apply hd.2.1.not_ge
    apply minimal
    refine ⟨hd.1, by omega, ?_⟩
    intro i hi hi'
    have x := ht (i + d) (by omega) (by unfold d at *; omega)
    rw [show n - p - (i + d) = n - (i + d + p) by omega,
      show n - p - (i + d + q) = n - (i + p + p) by unfold d; omega] at x
    exact (hs i hi (by omega)).trans ((hs (i + p) (by omega) (by omega)).trans
      (x.symm.trans (hs (i + d) (by omega) (by omega)).symm))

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
      have hprev := r.2 q 2 (prior h3 hle)
      obtain ⟨u, hu⟩ := shortest r hprev
      exact (monotone m hu.1).trans (ih (i - p) (by have := m.1.1; omega) late u hu)
    · omega

private lemma extend {w : ℕ → ℕ} {n p b : ℕ} (now : Rep w n p 2)
    (before : Rep w (n - p) p b) : Rep w n p (b + 1) := by
  obtain ⟨hp, hf, hs⟩ := now
  obtain ⟨_, hl, he⟩ := before
  rw [Rep, Nat.succ_mul]
  refine ⟨hp, by omega, ?_⟩
  intro i hi hi'
  by_cases early : i ≤ 2 * p
  · exact hs i hi early
  have e := he (i - p) (by omega) (by omega)
  rwa [show n - p - (i - p) = n - i by omega,
    show n - p - (i - p + p) = n - (i + p) by omega] at e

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
        have hpr := monotone mi hr.1
        have hu := ih (i - p) (by omega) (fun j hj hj' => run j hj (by omega)) r hr
        have eq : r = p := by omega
        subst r
        exact extend mi.1 (ib (i - p) hsub (by omega) hr)
    have high := (rules' n (by omega)).2 p _ (force M n (by omega) le_rfl m)
    have low := bound n (by omega)
    omega

private lemma localWitness {w : ℕ → ℕ} {K P M : ℕ}
    (rules' : ∀ i, K ≤ i → Rule w i)
    (bound : ∀ i, K ≤ i → w i ≤ M)
    (atThree : ∀ i, K ≤ i → w i = 3 → ∃ p, p ≤ P ∧ Rep w i p 2)
    (hPK : K ≤ P) :
    ∃ W : ℕ, ∀ n, K + W ≤ n → 3 ≤ w n →
      ∃ p, w n * p ≤ W ∧ Rep w n p (w n - 1) := by
  let D := (P + 1) * (M * P) + 1
  refine ⟨M * (D + P), ?_⟩
  intro n hn hn3
  have rule := rules' n (by omega)
  have hm := bound n (by omega)
  by_cases he : w n = 3
  · obtain ⟨p, hp, r⟩ := atThree n (by omega) he
    exact ⟨p, Nat.mul_le_mul hm (by omega), by rw [he]; exact r⟩
  obtain ⟨p, r⟩ := rule.1
  have r3 : Rep w n p 3 := weaken r (by omega)
  suffices p ≤ D by exact ⟨p, Nat.mul_le_mul hm (by omega), r⟩
  by_contra! h
  have hD : D ≤ M * (D + P) :=
    le_trans (Nat.le_add_right _ P) (Nat.le_mul_of_pos_left _ (by omega))
  have run : ∀ j, n - D ≤ j → j ≤ n → 3 ≤ w j := by
    intro j hj hj'
    have hs : Rep w j p 2 := by
      have hsub := prior r3 (show n - j ≤ p by omega)
      rwa [show n - (n - j) = j by omega] at hsub
    exact (rules' j (by omega)).2 p 2 hs
  obtain ⟨s, hs⟩ := shortest rule hn3
  have bad := decay rules' bound (boundCube rules' atThree hPK) (n - D)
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
    have e : (w n - 1) * p + p = w n * p := by
      rw [← Nat.succ_mul, show (w n - 1).succ = w n by omega]
    have r : Rep w m p (w n - 1) := by
      refine ⟨hpos, by omega, ?_⟩
      intro j hj hj'
      rw [← eq j hj (by omega), ← eq (j+p) (by omega) (by omega)]
      exact hcop j hj hj'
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
  obtain ⟨x,y,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite window
  obtain ⟨a,b,lt,same⟩ : ∃ a b, a < b ∧ window a = window b := by
    rcases ne.lt_or_gt with h | h
    · exact ⟨x,y,h,eq⟩
    · exact ⟨y,x,h,eq.symm⟩
  have per (t : ℕ) : w (K + a + t) = w (K + b + t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases near : t < W
      · exact congrArg Fin.val (congrFun same ⟨t, near⟩)
      have ex (j : ℕ) (hj : 0 < j) (hj' : j ≤ W) :
          w (K + a + t - j) = w (K + b + t - j) := by
        rw [show K + a + t - j = K + a + (t - j) by omega,
          show K + b + t - j = K + b + (t - j) by omega]
        exact ih (t-j) (by omega)
      exact le_antisymm
        (transfer rules' low loc (by omega) (by omega) ex)
        (transfer rules' low loc (by omega) (by omega) fun j hj hj' => (ex j hj hj').symm)
  let d := b - a
  let n := K + b + M * d
  have r : Rep w n d M := by
    refine ⟨by unfold d; omega, by unfold n d; omega, ?_⟩
    intro i hi hi'
    rw [show n - i = K + b + (M * d - i) by unfold n; omega,
      show n - (i + d) = K + a + (M * d - i) by unfold n d at *; omega]
    exact (per _).symm
  exact (bound n (by unfold n; omega)).not_gt ((rules' n (by unfold n; omega)).2 d M r)

-- The bound changes only in the terminating case, where the last
-- pre-termination output may introduce a value absent from the seed.
private lemma guardedBound {w : ℕ → ℕ} {K : ℕ}
    (positive : ∀ i, K ≤ i → 1 ≤ w i)
    (rules' : ∀ i, K ≤ i → Rule w i) :
    ∃ M, 2 ≤ M ∧ ∀ i, K ≤ i → (∀ j, K ≤ j → j ≤ i → w j ≠ 1) → w i ≤ M := by
  by_cases done : ∃ n, K ≤ n ∧ w n = 1
  · obtain ⟨n, hn, h⟩ := done
    refine ⟨n + 2, by omega, ?_⟩
    intro i hi guard
    have lt : i < n := lt_of_not_ge fun le => guard n hn le h
    obtain ⟨p, hp, hf, _⟩ := (rules' i hi).1
    have := Nat.le_mul_of_pos_right (w i - 1) hp
    omega
  let M := (Finset.range K).sup w + 2
  refine ⟨M, by unfold M; omega, ?_⟩
  have all (i : ℕ) : w i ≤ M := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i < K
      · have : w i ≤ (Finset.range K).sup w :=
          Finset.le_sup (f := w) (Finset.mem_range.mpr small)
        unfold M
        omega
      have hk : K ≤ i + 1 := by omega
      have hn : w (i + 1) ≠ 1 := fun e => done ⟨i + 1, hk, e⟩
      have pos := positive _ hk
      obtain ⟨p, r⟩ := (rules' _ hk).1
      obtain ⟨hp, hfit, hs⟩ := weaken r (show 1 ≤ w (i + 1) - 1 by omega)
      rw [one_mul] at hfit hs
      have e := hs 1 (by decide) hp
      rw [show i + 1 - 1 = i by omega, show i + 1 - (1 + p) = i - p by omega] at e
      rw [e]
      exact ih _ (by omega)
  exact fun i _ _ => all i

private lemma deadline {w : ℕ → ℕ} {K M : ℕ}
    (positive : ∀ i, K ≤ i → 1 ≤ w i)
    (rules' : ∀ i, K ≤ i → Rule w i)
    (ub : ∀ i, K ≤ i → (∀ j, K ≤ j → j ≤ i → w j ≠ 1) → w i ≤ M)
    (B : ℕ) : ∃ n, K ≤ n ∧ ((∀ j, K ≤ j → j ≤ n → w j ≠ 1) →
        w n = 3 ∧ ∀ p, Rep w n p 2 → B < p) := by
  classical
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
    apply bad
    refine ⟨i, hi, fun _ => ⟨eq, fun p h => ?_⟩⟩
    exact lt_of_not_ge fun le => none ⟨p, by omega, h⟩
  obtain ⟨W, hw⟩ := localWitness rules' bound short (by omega)
  exact finiteWindow rules' lo bound hw

end CurlingRecords

open CurlingRecords

theorem OMA.solution : OMA.R_oeis_a116909_R1.H1 := by
  intro R spec L hl
  have eq : R = CurlingRecords.Rep := by
    funext w n p b
    exact propext (spec w n p b)
  subst R
  have hp := fun i hi => (rules hl i hi).1
  have hr := fun i hi => (rules hl i hi).2
  obtain ⟨M, hM, hu⟩ := guardedBound hp hr
  refine ⟨word L, M, hM, output L, ?_, deadline hp hr hu⟩
  intro i hi guard
  have h := hp i hi
  have h' := guard i hi le_rfl
  exact ⟨by omega, hu i hi guard, hr i hi⟩
