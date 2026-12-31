import OMAStatements.S_kolakoski_recurrent

-- Credit: @mikkolaaks0
-- Source: https://arxiv.org/abs/2611.06878 (Question 1)
-- Related: https://arxiv.org/abs/2002.08306 (Della Corte, regular prefixes)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385987
-- by @winsid96 for lift_prefix, elementary run facts and the final shift argument.

/-!
Write d_h(a) for the distance between the h-th iterates of a and a+1
under the run boundary map s. We prove that recurrence is equivalent
to these gaps attaining one somewhere on a ≥ 2 for every h.

In two steps each interval of length d grows to at least 2d−2.
Once a gap separates it therefore grows at least exponentially,
with a uniform two-step delay to leave size two. It suffices to find
slow expansion at one later scale. Only the two positions of a double
one need to be tested. An isolated one automatically gives another
level by pulling the interval back to a singleton run.

The final section proves necessity by desubstituting a copy of the word
starting at 1. Thus the growth conditions are exact, even though we
leave their proof open.
-/

namespace OMA.R_kolakoski_recurrent_R2

/-- A surviving interval based at the first one of a double one. -/
def H1 : Prop :=
  ∀ K s : ℕ → ℕ,
    (∀ i, K i = 1 ∨ K i = 2) → K 0 = 1 → s 0 = 0 →
    (∀ i, s (i+1) = s i + K i) →
    (∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2) →
    ∀ h : ℕ, 2 ≤ h →
    (∃ a : ℕ, 2 ≤ a ∧ a%2 = 0 ∧ K a = 1 ∧ K (a+1) = 1 ∧
      s^[h] (a+1) = s^[h] a + 1) →
    ∃ t ≥ h, ∃ b ≥ 2, s^[h+3+2*t] (b+1) ≤ s^[h+3+2*t] b + 2^t + 1

/-- A surviving interval based at the second one of a double one. -/
def H2 : Prop :=
  ∀ K s : ℕ → ℕ,
    (∀ i, K i = 1 ∨ K i = 2) → K 0 = 1 → s 0 = 0 →
    (∀ i, s (i+1) = s i + K i) →
    (∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2) →
    ∀ h : ℕ, 2 ≤ h →
    (∃ a : ℕ, 2 ≤ a ∧ a%2 = 0 ∧ K a = 1 ∧ K (a-1) = 1 ∧
      s^[h] (a+1) = s^[h] a + 1) →
    ∃ t ≥ h, ∃ b ≥ 2, s^[h+3+2*t] (b+1) ≤ s^[h+3+2*t] b + 2^t + 1

/-- Expanding equal blocks from indices of the same parity preserves
both their total length and every symbol of the expanded blocks. -/
lemma lift_prefix {K s : ℕ → ℕ} (h0 : s 0 = 0)
    (hs : ∀ j, s (j+1) = s j + K j)
    (hr : ∀ j i, s j ≤ i → i < s (j+1) → K i = if j % 2 = 0 then 1 else 2)
    {p m : ℕ} (hp : p % 2 = 0) (h : ∀ t < m, K (p+t) = K t) :
    s (p+m) = s p + s m ∧ ∀ i < s m, K (s p+i) = K i := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    obtain ⟨len, eq⟩ := ih (fun t ht => h t (by omega))
    have last := h m (by omega)
    have next : s (p+m+1) = s p + s (m+1) := by
      rw [hs, len, last, hs, Nat.add_assoc]
    refine ⟨next, fun i hi => ?_⟩
    by_cases small : i < s m
    · exact eq i small
    rw [hr (p+m) (s p+i) (by omega) (by omega), hr m i (by omega) hi,
      show (p+m) % 2 = m % 2 by omega]

variable {K s : ℕ → ℕ}

lemma basics (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2) :
    StrictMono s ∧ (∀ i, ∃ j, s j ≤ i ∧ i < s (j+1)) ∧
    (∀ i, K i ≠ K (i+1) ∨ K (i+1) ≠ K (i+2)) := by
  have inc (j : ℕ) : s j < s (j+1) := by
    have := val j
    rw [hs]
    omega
  have cover (i : ℕ) : ∃ j, s j ≤ i ∧ i < s (j+1) := by
    induction i with
    | zero => exact ⟨0,h0.le,by have := inc 0; omega⟩
    | succ i ih =>
      obtain ⟨j,lo,hi⟩ := ih
      by_cases h : i+1 < s (j+1)
      · exact ⟨j,by omega,h⟩
      · exact ⟨j+1,by omega,by have := inc (j+1); omega⟩
  have triple (i : ℕ) : K i ≠ K (i+1) ∨ K (i+1) ≠ K (i+2) := by
    obtain ⟨j,lo,hi⟩ := cover i
    have change : K i ≠ K (s (j+1)) := by
      rw [hr j i lo hi,hr (j+1) _ le_rfl (inc _)]
      split_ifs <;> omega
    have := hs j
    have := val j
    rcases (show s (j+1) = i+1 ∨ s (j+1) = i+2 by omega) with e | e <;>
      rw [e] at change <;> omega
  exact ⟨strictMono_nat_of_lt_succ inc,cover,triple⟩

lemma growGap (mono : StrictMono s) (a b : ℕ) (ab : a ≤ b) :
    s a + (b-a) ≤ s b := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b ab ih => have h : s b < s (b+1) := mono (Nat.lt_succ_self b); omega

lemma scale_step (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (j : ℕ) : s (s (j+1)) = s (s j) + K j * (if j%2=0 then 1 else 2) := by
  have hi := hs j
  have a := hr j (s j) le_rfl (by have := val j; omega)
  rcases val j with h|h
  · rw [hs j,h,hs (s j),a,one_mul]
  · have b := hr j (s j+1) (by omega) (by omega)
    rw [hs j,h,hs (s j+1),hs (s j),a,b]
    omega

/-- The state variable ranges from zero to two. The surplus at
an odd index carrying a two pays for either adjacent singleton. -/
lemma two_steps (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (a b : ℕ) (ab : a ≤ b) :
    s (s a) + 2*(b-a) ≤ s (s b) + 2 := by
  have triple := (basics val hs h0 hr).2.2
  let f (i : ℕ) :=
    if i%2 = 0 then (if K i = 1 ∧ K (i+1) = 1 then 2 else 1)
    else (if K i = 2 then 0 else 1)
  have pay (i : ℕ) : 2 + f (i+1) ≤ K i * (if i%2=0 then 1 else 2) + f i := by
    have := triple i
    have := val i
    have := val (i+1)
    have := val (i+2)
    by_cases h : i % 2 = 0
    · have h' : (i+1)%2 ≠ 0 := by omega
      simp only [f,if_pos h,if_neg h',mul_one]
      split_ifs <;> omega
    · have h' : (i+1)%2 = 0 := by omega
      simp only [f,if_neg h,if_pos h']
      rcases val i with k|k
      · have nt : ¬(K (i+1) = 1 ∧ K (i+1+1) = 1) := by
          rintro ⟨a,b⟩
          apply (triple i).elim
          · exact fun ne => ne (k.trans a.symm)
          · exact fun ne => ne (a.trans b.symm)
        rw [if_neg nt,k]
        decide
      · rw [k]
        split_ifs <;> decide
  suffices s (s a) + 2*(b-a) + f b ≤ s (s b) + f a by
    have h : f a ≤ 2 := by unfold f; split_ifs <;> omega
    omega
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    rw [scale_step val hs hr b]
    have := pay b
    omega

lemma beyond_two (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (a b : ℕ) (ab : a+2 ≤ b) : s (s a)+3 ≤ s (s b) := by
  have mono := (basics val hs h0 hr).1
  apply le_trans _ (mono.monotone (mono.monotone ab))
  rw [scale_step val hs hr (a+1),scale_step val hs hr a]
  have := val a
  have := val (a+1)
  split_ifs <;> omega

/-- After separation, an adjacent interval has at least 2^t + 2
descendants two plus 2t levels later. -/
lemma exponential (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (a j : ℕ) (sep : s^[j] a + 2 ≤ s^[j] (a+1)) (t : ℕ) :
    s^[j+2+2*t] a + 2^t + 2 ≤ s^[j+2+2*t] (a+1) := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero,add_zero,pow_zero,Function.iterate_succ_apply']
    have h := beyond_two val hs h0 hr _ _ sep
    omega
  | succ t ih =>
    let k := j+2+2*t
    let x := s^[k] a
    let y := s^[k] (a+1)
    change x + 2^t + 2 ≤ y at ih
    rw [show j+2+2*(t+1)=k+1+1 by dsimp only [k]; omega, pow_succ]
    simp only [Function.iterate_succ_apply']
    change s (s x) + 2^t*2 + 2 ≤ s (s y)
    have xy : x ≤ y := le_trans (Nat.le_add_right x (2^t+2)) (by rw [← Nat.add_assoc]; exact ih)
    have h := two_steps val hs h0 hr x y xy
    have e : y - x + x = y := Nat.sub_add_cancel xy
    linarith only [h,ih,e]

lemma earlier (mono : StrictMono s) (a h : ℕ)
    (eq : s^[h] (a+1) = s^[h] a + 1) :
    ∀ i ≤ h, s^[i] (a+1) = s^[i] a + 1 := by
  intro i hi
  have x : s^[i] a < s^[i] (a+1) := (mono.iterate i) (Nat.lt_succ_self a)
  have y := growGap (mono.iterate (h-i)) _ _ x.le
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel hi] at y
  omega

lemma survival (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (a h : ℕ) (eq : s^[h] (a+1) = s^[h] a + 1) :
    (∀ i < h, K (s^[i] a) = 1) ∧ (∀ i, i+1 < h → s^[i] a % 2 = 0) := by
  have mono := (basics val hs h0 hr).1
  have one (i : ℕ) (hi : i < h) : K (s^[i] a) = 1 := by
    have e := earlier mono a h eq (i+1) hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      earlier mono a h eq i hi.le, hs] at e
    omega
  refine ⟨one, fun i h' => ?_⟩
  have e := one (i+1) h'
  rw [Function.iterate_succ_apply',hr (s^[i] a) _ le_rfl (mono (Nat.lt_succ_self _))] at e
  split at e <;> omega

/-- Pull a singleton run back by one level. A unit gap at a maximal
depth can only start inside a double one. -/
lemma pull_single (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (fst : K 0 = 1) (a h : ℕ) (a2 : 2 ≤ a)
    (one : K a = 1) (before : K (a-1) ≠ 1) (after : K (a+1) ≠ 1)
    (eq : s^[h] (a+1) = s^[h] a + 1) :
    ∃ b ≥ 2, s^[h+1] (b+1) = s^[h+1] b + 1 := by
  obtain ⟨mono,cov,_⟩ := basics val hs h0 hr
  obtain ⟨b,lo,hi⟩ := cov a
  have e := hr b a lo hi
  have l : s b = a := by
    by_contra hn
    have := hr b (a-1) (by omega) (by omega)
    omega
  have r : s (b+1) = a+1 := by
    by_contra hn
    have := hr b (a+1) (by omega) (by omega)
    omega
  have s1 : s 1 = 1 := by rw [hs 0,h0,fst]
  have b2 : 2 ≤ b := mono.lt_iff_lt.mp (show s 1 < s b by omega)
  exact ⟨b,b2,by rw [Function.iterate_succ_apply, Function.iterate_succ_apply,r,l,eq]⟩

lemma all_depths (left : H1) (right : H2) (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (fst : K 0 = 1) (h : ℕ) (h2 : 2 ≤ h) :
    ∃ a ≥ 2, s^[h] (a+1) = s^[h] a + 1 := by
  have mono := (basics val hs h0 hr).1
  induction h, h2 using Nat.le_induction with
  | base =>
    have s1 : s 1 = 1 := by rw [hs 0,h0,fst]
    have k1 : K 1 = 2 := hr 1 1 s1.le (show 1 < s 2 by have := mono (by decide : 1 < 2); omega)
    have s2 : s 2 = 3 := by rw [hs 1,s1,k1]
    have k2 : K 2 = 2 := hr 1 2 (by omega) (show 2 < s 2 by omega)
    have s3 : s 3 = 5 := by rw [hs 2,s2,k2]
    have k4 : K 4 = 1 := hr 2 4 (by omega) (show 4 < s 3 by omega)
    have sk : K (s 4) = 1 := hr 4 _ le_rfl (mono (Nat.lt_succ_self 4))
    exact ⟨4, by decide, show s (s (4+1)) = s (s 4)+1 by rw [hs 4,k4,hs,sk]⟩
  | succ h h2 ih =>
    obtain ⟨a,a2,eq⟩ := ih
    obtain ⟨ones,ev⟩ := survival val hs h0 hr a h eq
    have one : K a = 1 := ones 0 (by omega)
    have even : a%2 = 0 := ev 0 (by omega)
    by_cases double : K (a+1) = 1 ∨ K (a-1) = 1
    · have slow : ∃ t ≥ h, ∃ b ≥ 2,
          s^[h+3+2*t] (b+1) ≤ s^[h+3+2*t] b + 2^t + 1 := by
        rcases double with l|r
        · exact left K s val fst h0 hs hr h h2 ⟨a,a2,even,one,l,eq⟩
        · exact right K s val fst h0 hs hr h h2 ⟨a,a2,even,one,r,eq⟩
      obtain ⟨t,_,b,b2,cap⟩ := slow
      refine ⟨b,b2,?_⟩
      have low : s^[h+1] b < s^[h+1] (b+1) := (mono.iterate (h+1)) (Nat.lt_succ_self b)
      by_contra missing
      have exp := exponential val hs h0 hr b (h+1) (by omega) t
      change s^[h+3+2*t] b + 2^t + 2 ≤ s^[h+3+2*t] (b+1) at exp
      omega
    · exact pull_single val hs h0 hr fst a h a2 one
        (fun e => double (Or.inr e)) (fun e => double (Or.inl e)) eq

/-- Two consecutive twos locate the start of their run exactly. -/
lemma mark22 (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (fst : K 0 = 1) (p : ℕ) (hp : 1 < p) (e : K p = 2) (f : K (p+1) = 2) :
    K (p-1) = 1 ∧ ∃ q, 1 < q ∧ s q = p := by
  obtain ⟨mono,cov,tr⟩ := basics val hs h0 hr
  have before : K (p-1) = 1 := by
    have := tr (p-1)
    rw [show p-1+1=p by omega,show p-1+2=p+1 by omega] at this
    have := val (p-1)
    omega
  obtain ⟨q,lo,hi⟩ := cov p
  have eq : s q = p := by
    by_contra hn
    have := hr q p lo hi
    have := hr q (p-1) (by omega) (by omega)
    omega
  have s1 : s 1 = 1 := by rw [hs 0,h0,fst]
  exact ⟨before,q,mono.lt_iff_lt.mp (by omega),eq⟩

lemma read_length (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2) (a : ℕ) :
    K a = 2 ↔ K (s a) = K (s a+1) := by
  have mono := (basics val hs h0 hr).1
  have first := hr a (s a) le_rfl (mono (Nat.lt_succ_self _))
  constructor
  · intro l
    exact first.trans (hr a _ (Nat.le_succ _) (by rw [hs,l]; omega)).symm
  · intro e
    rcases val a with one|two
    · have eq : s (a+1) = s a+1 := by rw [hs,one]
      rw [← eq,hr (a+1) _ le_rfl (mono (Nat.lt_succ_self _)),first] at e
      split_ifs at e <;> omega
    · exact two

/-- Two matching words at boundaries give matching run lengths on
a block half as long. No information before the copies is needed. -/
lemma halve (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2) (fst : K 0 = 1)
    (q m : ℕ) (copy : ∀ t < 2*m, K (s q + t) = K (1+t)) :
    ∀ i < m, K (q+i) = K (1+i) := by
  have s1 : s 1 = 1 := by rw [hs 0,h0,fst]
  have step (i : ℕ) (hi : i < m) (t : ℕ) (ht : t ≤ 2*i)
      (x : s (q+i) = s q + t) (y : s (1+i) = 1 + t) : K (q+i) = K (1+i) := by
    have eq : K (q+i) = 2 ↔ K (1+i) = 2 := by
      rw [read_length val hs h0 hr (q+i), read_length val hs h0 hr (1+i),
        x,y,Nat.add_assoc (s q) t 1,copy t (by omega),copy (t+1) (by omega),Nat.add_assoc]
    have := val (q+i)
    have := val (1+i)
    omega
  have arrive (i : ℕ) (hi : i ≤ m) :
      ∃ t ≤ 2*i, s (q+i) = s q+t ∧ s (1+i) = 1+t := by
    induction i with
    | zero => exact ⟨0,le_rfl,rfl,s1⟩
    | succ i ih =>
      obtain ⟨t,ht,x,y⟩ := ih (by omega)
      have same := step i hi t ht x y
      have := val (q+i)
      refine ⟨t+K (q+i),by omega,?_,?_⟩
      · rw [← Nat.add_assoc,hs,x,Nat.add_assoc]
      · rw [← Nat.add_assoc,hs,y,Nat.add_assoc,same]
  intro i hi
  obtain ⟨t,ht,x,y⟩ := arrive i hi.le
  exact step i hi t ht x y

/-- A copy starting with 22 recovers both ends of a unit interval.
Thus uniform separation at depth h forbids even a second occurrence
of the word at 1 of length 2^(h+1). -/
lemma unit_of_copy (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (fst : K 0 = 1) (h p : ℕ) (hp : 1 < p)
    (copy : ∀ t < 2^(h+1), K (p+t) = K (1+t)) :
    ∃ a ≥ 2, s^[h] (a+1) = p ∧ s^[h] a + 1 = p := by
  have theFirst (z : ℕ) (hz : 1 < z) (n : ℕ)
      (occ : ∀ t < 2^(n+1), K (z+t) = K (1+t)) :
      K (z-1) = 1 ∧ ∃ q, 1 < q ∧ s q = z := by
    have m := (basics val hs h0 hr).1
    have s1 : s 1 = 1 := by rw [hs 0,h0,fst]
    have k1 : K 1 = 2 := hr 1 1 s1.le (show 1 < s 2 by have := m (by decide : 1 < 2); omega)
    have s2 : s 2 = 3 := by rw [hs 1,s1,k1]
    have k2 : K 2 = 2 := hr 1 2 (by omega) (show 2 < s 2 by omega)
    have lb : 2 ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n+1 by omega)
    exact mark22 val hs h0 hr fst z hz ((occ 0 (by omega)).trans k1)
      ((occ 1 (by omega)).trans k2)
  induction h generalizing p with
  | zero =>
    have e := (theFirst p hp 0 copy).1
    have k2 : K p = 2 := by
      have s1 : s 1 = 1 := by rw [hs 0,h0,fst]
      have m := (basics val hs h0 hr).1
      exact (copy 0 (by decide)).trans (hr 1 1 s1.le
        (show 1 < s 2 by have := m (by decide : 1 < 2); omega))
    have no : p ≠ 2 := by
      rintro rfl
      have c := copy 1 (by decide)
      have t := (basics val hs h0 hr).2.2 1
      have d := copy 0 (by decide)
      norm_num at t d c
      omega
    exact ⟨p-1,by omega,show p-1+1 = p by omega,show p-1+1 = p by omega⟩
  | succ h ih =>
    obtain ⟨_,q,hq,rfl⟩ := theFirst p hp (h+1) copy
    rw [pow_succ'] at copy
    have cp := halve val hs h0 hr fst q (2^(h+1)) copy
    obtain ⟨a,ha,e₁,e₂⟩ := ih q hq cp
    have before := (theFirst q hq h cp).1
    have atQ : s^[h] a = q-1 := by omega
    refine ⟨a,ha,?_,?_⟩
    · rw [Function.iterate_succ_apply',e₁]
    · rw [Function.iterate_succ_apply',atQ]
      have step := hs (q-1)
      rw [show q-1+1=q by omega,before] at step
      exact step.symm

/-- Recurrence supplies the slow-expansion test at every prescribed
scale. There is no parity assumption on the new starting point. -/
lemma slow_of_recurrence (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2)
    (fst : K 0 = 1)
    (recur : ∀ i n N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ t : ℕ, t < n → K (j + t) = K (i + t))
    (h t : ℕ) :
    ∃ b ≥ 2, s^[h+3+2*t] (b+1) ≤ s^[h+3+2*t] b + 2^t + 1 := by
  let d := h+3+2*t
  obtain ⟨p,hp,cp⟩ := recur 1 (2^(d+1)) 2
  obtain ⟨a,ha,e₁,e₂⟩ := unit_of_copy val hs h0 hr fst d p hp cp
  refine ⟨a,ha,?_⟩
  change s^[d] (a+1) ≤ s^[d] a + 2^t + 1
  rw [e₁, ← e₂]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) 1

lemma converse (recur : ∀ K : ℕ → ℕ, OMA.S_kolakoski_recurrent.IsKolakoski K →
    ∀ i n N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ t : ℕ, t < n → K (j + t) = K (i + t)) :
    H1 ∧ H2 := by
  constructor <;> intro K s val fst h0 hs hr h _ _ <;>
    exact ⟨h,le_rfl,slow_of_recurrence val hs h0 hr fst (recur K ⟨val,fst,s,h0,hs,hr⟩) h h⟩

/-- Expansion of a unit gap first gives 12, then repeated lifting
gives a prefix exceeding any prescribed length. -/
lemma returns (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2) (fst : K 0 = 1)
    (units : ∀ h : ℕ, 2 ≤ h → ∃ a ≥ 2, s^[h] (a+1) = s^[h] a + 1)
    (n : ℕ) : ∃ p > 0, p%2 = 0 ∧ ∀ t < n, K (p+t) = K t := by
  have mono := (basics val hs h0 hr).1
  have s1 : s 1 = 1 := by rw [hs 0,h0,fst]
  have k1 : K 1 = 2 := hr 1 1 s1.le (show 1 < s 2 by have := mono (by decide : 1 < 2); omega)
  have s2 : s 2 = 3 := by rw [hs 1,s1,k1]
  have growth (i : ℕ) : i + 3 ≤ s (i+2) := by
    have := growGap mono 2 (i+2) (by omega)
    omega
  obtain ⟨a,a2,e⟩ := units (n+3) (by omega)
  obtain ⟨one,ev⟩ := survival val hs h0 hr a (n+3) e
  have cp (i : ℕ) (hi : i ≤ n) : ∀ t < i+2, K (s^[i+1] a+t) = K t := by
    induction i with
    | zero =>
      have aa : a%2 = 0 := ev 0 (by omega)
      have ka : K a = 1 := one 0 (by omega)
      have h : s (a+1) = s a + 1 := by rw [hs,ka]
      intro t ht
      change K (s a+t) = K t
      interval_cases t
      · exact (one 1 (by omega)).trans fst.symm
      · rw [← h,hr (a+1) _ le_rfl (mono (Nat.lt_succ_self _)),if_neg (by omega : (a+1)%2 ≠ 0),k1]
    | succ i ih =>
      have next := (lift_prefix h0 hs hr (ev (i+1) (by omega)) (ih (by omega))).2
      intro t ht
      rw [Function.iterate_succ_apply']
      exact next t (lt_of_lt_of_le ht (growth i))
  refine ⟨s^[n+1] a,?_,ev (n+1) (by omega),fun t ht => cp n le_rfl t (by omega)⟩
  have z : ∀ i, s^[i] 0 = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih,h0]
  exact (z (n+1)) ▸ (mono.iterate (n+1)) (show 0 < a by omega)

lemma sufficient (val : ∀ i, K i = 1 ∨ K i = 2)
    (hs : ∀ i, s (i+1) = s i + K i) (h0 : s 0 = 0)
    (hr : ∀ i x, s i ≤ x → x < s (i+1) → K x = if i % 2 = 0 then 1 else 2) (fst : K 0 = 1)
    (units : ∀ h : ℕ, 2 ≤ h → ∃ a ≥ 2, s^[h] (a+1) = s^[h] a + 1) :
    ∀ i n N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ t : ℕ, t < n → K (j + t) = K (i + t) := by
  have positive (n : ℕ) : ∃ p > 0, ∀ t < n, K (p+t) = K t := by
    obtain ⟨p,hp,_,cp⟩ := returns val hs h0 hr fst units n
    exact ⟨p,hp,cp⟩
  -- Compose positive shifts to place a copy beyond any requested cutoff.
  have far (N n : ℕ) : ∃ p ≥ N, ∀ t < n, K (p+t) = K t := by
    induction N generalizing n with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ N ih =>
      obtain ⟨p, hp, matchp⟩ := ih n
      obtain ⟨q, hq, matchq⟩ := positive (p+n)
      refine ⟨q+p, by omega, fun t ht => ?_⟩
      rw [Nat.add_assoc, matchq _ (by omega), matchp _ ht]
  intro i n N
  obtain ⟨p, hp, copy⟩ := far N (i+n)
  exact ⟨p+i, by omega, fun t ht => by rw [Nat.add_assoc, copy _ (by omega)]⟩

theorem main : H1 → H2 → type_of% @OMA.S_kolakoski_recurrent.main := by
  intro left right K hk
  obtain ⟨val,fst,s,h0,hs,hr⟩ := hk
  exact sufficient val hs h0 hr fst (all_depths left right val hs h0 hr fst)

end OMA.R_kolakoski_recurrent_R2
