import OMAReductions.R_oeis_a247225_R1

-- Reduction oeis-a247225.R1.H2.R3 of step oeis-a247225.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a247225_R1_H2_R3

open OMA.S_oeis_a247225

/- The hypotheses only concern steps at which a prime occurs as a factor
for the first time. No upper bound on the growth of the sequence is used. -/

/-- The first multiple of a new prime p is larger than 2p. -/
def H1 : Prop := ∀ k p : ℕ, p.Prime → p ∣ a (k+5) →
  (∀ x ∈ terms k, ¬ p ∣ x) → 2*p < a (k+5)

/-- At each such arrival from 31 on, the odd composites strictly between
twice this prime and twice the following prime have all been played. -/
def H2 : Prop := ∀ k p : ℕ, 31 ≤ p → p.Prime → p ∣ a (k+5) →
  (∀ x ∈ terms k, ¬ p ∣ x) → ∀ m : ℕ, 2*p < m → Odd m → ¬ m.Prime →
  (∀ q : ℕ, q.Prime → p < q → m < 2*q) → m ∈ terms k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/oeis-a247225.R1.lean (via LTS Wiki)
-- Prefix lemmas and well-definedness adapted from @RoaringRagnar.
lemma terms_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

private lemma reverse_terms_succ (n : ℕ) :
    (terms (n+1)).reverse = (terms n).reverse ++ [next (terms n)] := by
  simp [terms]

private lemma reverse_terms_prefix {n m : ℕ} (h : n ≤ m) :
    (terms n).reverse <+: (terms m).reverse := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [reverse_terms_succ]
    exact ih.trans (List.prefix_append ..)

private lemma reverse_terms_getD {n m i : ℕ} (h : n ≤ m) (hi : i < n+4) :
    (terms m).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  obtain ⟨tail,he⟩ := reverse_terms_prefix h
  rw [← he, List.getD_append]
  simpa [terms_length] using hi

private lemma a_from_terms {n k : ℕ} (hn : 1 ≤ n) (hkn : n ≤ k+4) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  unfold a
  rcases le_total n k with h | h
  · symm
    exact reverse_terms_getD h (by omega)
  · exact reverse_terms_getD h (by omega)

private lemma a_at_next (k : ℕ) : a (k+5) = next (terms k) := by
  rw [a_from_terms (k := k+1) (by omega) (by omega),reverse_terms_succ,
    List.getD_append_right]
  · simp [terms_length]
  · simp [terms_length]

private lemma a_from_front (k i : ℕ) (hi : i < k+4) :
    (terms k).getD i 0 = a (k+4-i) := by
  rw [a_from_terms (k := k) (by omega) (by omega), List.getD_reverse]
  · rw [terms_length, show k+4-1-(k+4-i-1)=i by omega]
  · rw [terms_length]; omega

private lemma member_le_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with h | h
    · simp [h]
    · exact (ih h).trans (by simp)

private lemma make_candidate {l : List ℕ} (h₂ : 1 < l.getD 2 0)
    (hc₀ : Nat.Coprime (l.getD 2 0) (l.getD 0 0))
    (hc₁ : Nat.Coprime (l.getD 2 0) (l.getD 1 0))
    (hpos : ∀ x ∈ l, 0 < x) (hlen : 3 ≤ l.length) : ∃ m, 0 < m ∧ m ∉ l ∧
      1 < Nat.gcd m (l.getD 2 0) ∧ Nat.Coprime m (l.getD 0 0 * l.getD 1 0) := by
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (l.sum+1)
  have bound (i : ℕ) (hi : i < l.length) : l.getD i 0 < p := by
    have hm : l.getD i 0 ∈ l := by rw [List.getD_eq_getElem _ 0 hi]; exact List.getElem_mem _
    exact lt_of_le_of_lt (member_le_sum hm) (by omega)
  have pos (i : ℕ) (hi : i < l.length) : 0 < l.getD i 0 := by
    apply hpos
    rw [List.getD_eq_getElem _ 0 hi]
    exact List.getElem_mem _
  have cp (i : ℕ) (hi : i < l.length) : Nat.Coprime p (l.getD i 0) := by
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (bound i hi)) (Nat.le_of_dvd (pos i hi) hd)
  refine ⟨p*l.getD 2 0, Nat.mul_pos pp.pos (by omega), ?_, ?_, ?_⟩
  · intro hm
    have hm' := member_le_sum hm
    have hl : p ≤ p*l.getD 2 0 := by simpa using Nat.mul_le_mul_left p (show 1 ≤ l.getD 2 0 by omega)
    omega
  · rw [Nat.gcd_eq_right (dvd_mul_left _ _)]
    exact h₂
  · exact ((cp 0 (by omega)).mul_right (cp 1 (by omega))).mul_left (hc₀.mul_right hc₁)

private lemma mem_terms_iff {m k : ℕ} :
    m ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k+4 ∧ a i = m := by
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm)
    have hil : i < k+4 := by simpa [terms_length] using hi
    refine ⟨i+1,by omega,by omega,?_⟩
    rw [a_from_terms (k := k) (by omega) (by omega), show i+1-1=i by omega,
      List.getD_eq_getElem _ 0 hi, he]
  · rintro ⟨i,h₀,h₁,rfl⟩
    rw [← List.mem_reverse]
    have hi : i-1 < (terms k).reverse.length := by simpa [terms_length] using (show i-1 < k+4 by omega)
    rw [a_from_terms (k := k) h₀ h₁, List.getD_eq_getElem _ 0 hi]
    exact List.getElem_mem _

private lemma terms_front (k : ℕ) :
    (terms k).getD 0 0 = a (k+4) ∧ (terms k).getD 1 0 = a (k+3) ∧
      (terms k).getD 2 0 = a (k+2) := by
  refine ⟨?_,?_,?_⟩
  · simpa using a_from_front k 0 (by omega)
  · simpa [show k+4-1 = k+3 by omega] using a_from_front k 1 (by omega)
  · simpa [show k+4-2 = k+2 by omega] using a_from_front k 2 (by omega)

private lemma terms_valid (k : ℕ) :
    let l := terms k
    (∀ x ∈ l, 0 < x) ∧ 1 < l.getD 0 0 ∧ 1 < l.getD 1 0 ∧ 1 < l.getD 2 0 ∧
    Nat.Coprime (l.getD 0 0) (l.getD 1 0) ∧ Nat.Coprime (l.getD 0 0) (l.getD 2 0) ∧
    Nat.Coprime (l.getD 1 0) (l.getD 2 0) := by
  induction k with
  | zero =>
    constructor
    · intro x hx
      simp [terms] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    · decide
  | succ k ih =>
    obtain ⟨hpos,h₀,h₁,h₂,c₀₁,c₀₂,c₁₂⟩ := ih
    have hcand := make_candidate h₂ c₀₂.symm c₁₂.symm hpos (by rw [terms_length]; omega)
    have h : 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
        1 < Nat.gcd (next (terms k)) ((terms k).getD 2 0) ∧
        Nat.Coprime (next (terms k)) ((terms k).getD 0 0 * (terms k).getD 1 0) :=
      Nat.sInf_mem hcand
    obtain ⟨hp,_,hg,hc⟩ := h
    obtain ⟨c,d⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [terms]
    refine ⟨?_,lt_of_lt_of_le hg (Nat.gcd_le_left _ hp),h₀,h₁,c,d,c₀₁⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hp
    · exact hpos x h

private lemma valid_next (k : ℕ) :
    0 < a (k+5) ∧ a (k+5) ∉ terms k ∧ 1 < Nat.gcd (a (k+5)) (a (k+2)) ∧
    Nat.Coprime (a (k+5)) (a (k+4) * a (k+3)) := by
  obtain ⟨hpos,_,_,h₂,_,c₀₂,c₁₂⟩ := terms_valid k
  obtain ⟨e,f,g⟩ := terms_front k
  rw [a_at_next,← e,← f,← g]
  exact Nat.sInf_mem (make_candidate h₂ c₀₂.symm c₁₂.symm hpos (by rw [terms_length]; omega))

private lemma greedy {k m : ℕ} (hm : 0 < m) (hn : m ∉ terms k)
    (hg : 1 < Nat.gcd m (a (k+2))) (hc : Nat.Coprime m (a (k+4) * a (k+3))) :
    a (k+5) ≤ m := by
  obtain ⟨e,f,g⟩ := terms_front k
  rw [← g] at hg
  rw [← e,← f] at hc
  rw [a_at_next]
  exact Nat.sInf_le (show m ∈ {x | 0 < x ∧ x ∉ terms k ∧
    1 < Nat.gcd x ((terms k).getD 2 0) ∧
    Nat.gcd x ((terms k).getD 0 0 * (terms k).getD 1 0) = 1} from ⟨hm,hn,hg,hc⟩)

private lemma prefix_mem {i k : ℕ} (hi : 1 ≤ i) (hk : i ≤ k+4) : a i ∈ terms k :=
  mem_terms_iff.mpr ⟨i,hi,hk,rfl⟩

private lemma included {j k : ℕ} (h : j ≤ k) : terms j ⊆ terms k := by
  intro x hx
  obtain ⟨i,u,v,rfl⟩ := mem_terms_iff.mp hx
  exact prefix_mem u (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/82f38815c37a674003173ec42a45d8365bdc8872/reductions/oeis-a247225.R1.H2.R2.lean (via LTS Wiki)
-- Finite certificate extended from @MistyDay86 to include the term 51.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/oeis-a065026.R1.lean#L1001-L1003 (via LTS Wiki)
private lemma nat_sInf_eq_val {S : Set ℕ} {b : ℕ} (hb : b ∈ S) (hmin : ∀ m ∈ S, b ≤ m) :
    sInf S = b :=
  le_antisymm (Nat.sInf_le hb) (le_csInf ⟨b, hb⟩ hmin)

/-- A finite certificate checks both admissibility and minimality of one entry. -/
private lemma advance {k : ℕ} {l : List ℕ} (h : terms k = l) (x : ℕ)
    (hx : 0 < x ∧ x ∉ l ∧ 1 < Nat.gcd x (l.getD 2 0) ∧
      Nat.gcd x (l.getD 0 0 * l.getD 1 0) = 1)
    (hm : ∀ i : Fin x, ¬ (0 < i.val ∧ i.val ∉ l ∧ 1 < Nat.gcd i.val (l.getD 2 0) ∧
      Nat.gcd i.val (l.getD 0 0 * l.getD 1 0) = 1)) :
    terms (k+1) = x :: l := by
  rw [terms, h]
  congr 1
  unfold next
  apply nat_sInf_eq_val hx
  intro m hmem
  exact le_of_not_gt fun hlt => hm ⟨m, hlt⟩ hmem

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private lemma first_entries : terms 56 =
    [51,44,29,75,38,203,125,36,161,95,24,253,175,18,23,77,40,69,133,34,45,19,32,65,57,28,85,39,14,17,33,26,119,15,22,91,27,20,13,63,10,143,49,12,121,35,6,11,7,16,55,21,8,25,9,4,5,3,2,1] := by
  have t0 : terms 0 = [5,3,2,1] := rfl
  have t1 := advance t0 4 (by decide +kernel) (by decide +kernel)
  have t2 := advance t1 9 (by decide +kernel) (by decide +kernel)
  have t3 := advance t2 25 (by decide +kernel) (by decide +kernel)
  have t4 := advance t3 8 (by decide +kernel) (by decide +kernel)
  have t5 := advance t4 21 (by decide +kernel) (by decide +kernel)
  have t6 := advance t5 55 (by decide +kernel) (by decide +kernel)
  have t7 := advance t6 16 (by decide +kernel) (by decide +kernel)
  have t8 := advance t7 7 (by decide +kernel) (by decide +kernel)
  have t9 := advance t8 11 (by decide +kernel) (by decide +kernel)
  have t10 := advance t9 6 (by decide +kernel) (by decide +kernel)
  have t11 := advance t10 35 (by decide +kernel) (by decide +kernel)
  have t12 := advance t11 121 (by decide +kernel) (by decide +kernel)
  have t13 := advance t12 12 (by decide +kernel) (by decide +kernel)
  have t14 := advance t13 49 (by decide +kernel) (by decide +kernel)
  have t15 := advance t14 143 (by decide +kernel) (by decide +kernel)
  have t16 := advance t15 10 (by decide +kernel) (by decide +kernel)
  have t17 := advance t16 63 (by decide +kernel) (by decide +kernel)
  have t18 := advance t17 13 (by decide +kernel) (by decide +kernel)
  have t19 := advance t18 20 (by decide +kernel) (by decide +kernel)
  have t20 := advance t19 27 (by decide +kernel) (by decide +kernel)
  have t21 := advance t20 91 (by decide +kernel) (by decide +kernel)
  have t22 := advance t21 22 (by decide +kernel) (by decide +kernel)
  have t23 := advance t22 15 (by decide +kernel) (by decide +kernel)
  have t24 := advance t23 119 (by decide +kernel) (by decide +kernel)
  have t25 := advance t24 26 (by decide +kernel) (by decide +kernel)
  have t26 := advance t25 33 (by decide +kernel) (by decide +kernel)
  have t27 := advance t26 17 (by decide +kernel) (by decide +kernel)
  have t28 := advance t27 14 (by decide +kernel) (by decide +kernel)
  have t29 := advance t28 39 (by decide +kernel) (by decide +kernel)
  have t30 := advance t29 85 (by decide +kernel) (by decide +kernel)
  have t31 := advance t30 28 (by decide +kernel) (by decide +kernel)
  have t32 := advance t31 57 (by decide +kernel) (by decide +kernel)
  have t33 := advance t32 65 (by decide +kernel) (by decide +kernel)
  have t34 := advance t33 32 (by decide +kernel) (by decide +kernel)
  have t35 := advance t34 19 (by decide +kernel) (by decide +kernel)
  have t36 := advance t35 45 (by decide +kernel) (by decide +kernel)
  have t37 := advance t36 34 (by decide +kernel) (by decide +kernel)
  have t38 := advance t37 133 (by decide +kernel) (by decide +kernel)
  have t39 := advance t38 69 (by decide +kernel) (by decide +kernel)
  have t40 := advance t39 40 (by decide +kernel) (by decide +kernel)
  have t41 := advance t40 77 (by decide +kernel) (by decide +kernel)
  have t42 := advance t41 23 (by decide +kernel) (by decide +kernel)
  have t43 := advance t42 18 (by decide +kernel) (by decide +kernel)
  have t44 := advance t43 175 (by decide +kernel) (by decide +kernel)
  have t45 := advance t44 253 (by decide +kernel) (by decide +kernel)
  have t46 := advance t45 24 (by decide +kernel) (by decide +kernel)
  have t47 := advance t46 95 (by decide +kernel) (by decide +kernel)
  have t48 := advance t47 161 (by decide +kernel) (by decide +kernel)
  have t49 := advance t48 36 (by decide +kernel) (by decide +kernel)
  have t50 := advance t49 125 (by decide +kernel) (by decide +kernel)
  have t51 := advance t50 203 (by decide +kernel) (by decide +kernel)
  have t52 := advance t51 38 (by decide +kernel) (by decide +kernel)
  have t53 := advance t52 75 (by decide +kernel) (by decide +kernel)
  have t54 := advance t53 29 (by decide +kernel) (by decide +kernel)
  have t55 := advance t54 44 (by decide +kernel) (by decide +kernel)
  exact advance t55 51 (by decide +kernel) (by decide +kernel)

private lemma initial (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 20) : Even (a (3*n-1)) := by
  rw [a_from_terms (k := 56) (by omega) (by omega), first_entries]
  interval_cases n <;> decide

private lemma small {m k : ℕ} (hk : 56 ≤ k) (hm : 1 < m) (hb : m < 63)
    (ho : Odd m) (hp : ¬ m.Prime) : m ∈ terms k := by
  apply included hk
  have tab : ∀ i : Fin 63, 1 < i.val → i.val % 2 = 1 → ¬ i.val.Prime →
      i.val ∈ terms 56 := by
    rw [first_entries]
    decide +kernel
  exact tab ⟨m,hb⟩ hm (Nat.odd_iff.mp ho) hp

private lemma first_factor {i p : ℕ} (hi : 1 ≤ i) (hp : p.Prime) (hd : p ∣ a i) :
    p ∈ terms 0 ∨ ∃ j, j+5 ≤ i ∧ p ∣ a (j+5) ∧ (∀ x ∈ terms j, ¬ p ∣ x) := by
  classical
  have ex : ∃ t, 1 ≤ t ∧ p ∣ a t := ⟨i,hi,hd⟩
  let t := Nat.find ex
  have ht : 1 ≤ t ∧ p ∣ a t := Nat.find_spec ex
  have hti : t ≤ i := Nat.find_min' ex ⟨hi,hd⟩
  by_cases hs : t ≤ 4
  · left
    have mem : a t ∈ terms 0 := prefix_mem ht.1 hs
    have h := ht.2
    simp [terms] at mem
    rcases mem with e|e|e|e
    · rw [e] at h
      rw [(Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hp.ne_one]
      decide
    · rw [e] at h
      rw [(Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hp.ne_one]
      decide
    · rw [e] at h
      rw [(Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one]
      decide
    · rw [e] at h
      exact (hp.ne_one (Nat.dvd_one.mp h)).elim
  right
  refine ⟨t-5, by omega, by rw [show t-5+5=t by omega];exact ht.2, ?_⟩
  intro x hx hpx
  obtain ⟨b,hb,hb',rfl⟩ := mem_terms_iff.mp hx
  have : t ≤ b := Nat.find_min' ex ⟨hb,hpx⟩
  omega

private lemma prime_link {k : ℕ} (hp : (a (k+5)).Prime) : a (k+5) ∣ a (k+2) := by
  by_contra hn
  have h := (valid_next k).2.2.1
  rw [(hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one] at h
  omega

/-- An unseen prime supplies a legal candidate for every prime of the anchor. -/
lemma unseen_bound {k r p : ℕ} (hr : r.Prime) (hd : r ∣ a (k+2))
    (hp : p.Prime) (hf : ∀ x ∈ terms k, ¬ p ∣ x) : a (k+5) ≤ r*p := by
  obtain ⟨_,_,_,_,_,c,d⟩ := terms_valid k
  obtain ⟨e,f,g⟩ := terms_front k
  rw [e,g] at c
  rw [f,g] at d
  have cop (i : ℕ) (hi : 1 ≤ i) (hb : i ≤ k+4) : Nat.Coprime p (a i) :=
    hp.coprime_iff_not_dvd.mpr (hf _ (prefix_mem hi hb))
  apply greedy (Nat.mul_pos hr.pos hp.pos)
  · exact fun h => hf _ h (dvd_mul_left _ _)
  · exact hr.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr.pos hp.pos))
      (Nat.dvd_gcd (dvd_mul_right _ _) hd))
  · exact ((c.symm.mul_right d.symm).of_dvd_left hd).mul_left
      ((cop _ (by omega) (by omega)).mul_right (cop _ (by omega) (by omega)))

/-- The first occurrence of p is a product r*p. Its other prime r is already
a term, and is the smallest prime of the anchor. -/
lemma introduction {k p : ℕ} (hp : p.Prime) (hd : p ∣ a (k+5))
    (hf : ∀ x ∈ terms k, ¬ p ∣ x) :
    ∃ r : ℕ, r.Prime ∧ r ∈ terms k ∧ a (k+5) = r*p ∧ r ∣ a (k+2) ∧
      ∀ s : ℕ, s.Prime → s ∣ a (k+2) → r ≤ s := by
  obtain ⟨hx,_,hg,hc⟩ := valid_next k
  obtain ⟨r,hr,hg'⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hrx := hg'.trans (Nat.gcd_dvd_left _ _)
  have hra := hg'.trans (Nat.gcd_dvd_right _ _)
  have c : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr fun h =>
    hf _ (prefix_mem (by omega) (by omega)) (h.trans hra)
  have he := le_antisymm (unseen_bound hr hra hp hf)
    (Nat.le_of_dvd hx (c.symm.mul_dvd_of_dvd_of_dvd hrx hd))
  refine ⟨r,hr,?_,he,hra,?_⟩
  · by_contra hn
    have h := greedy hr.pos hn (by rw [Nat.gcd_eq_left hra];exact hr.one_lt)
      (hc.of_dvd_left hrx)
    have hlt : r < r*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hr.pos
    omega
  · intro s hs hsa
    exact le_of_mul_le_mul_right (he.ge.trans (unseen_bound hs hsa hp hf)) hp.pos

/-- The order of new prime factors is unconditional. -/
lemma earlier_factor {k p q : ℕ} (hp : p.Prime) (hd : p ∣ a (k+5))
    (hf : ∀ x ∈ terms k, ¬ p ∣ x) (hq : q.Prime) (hlt : q < p) :
    ∃ x ∈ terms k, q ∣ x := by
  obtain ⟨r,hr,_,he,hra,_⟩ := introduction hp hd hf
  by_contra! h
  exact (not_lt_of_ge (unseen_bound hr hra hq h)) (he ▸ Nat.mul_lt_mul_of_pos_left hlt hr.pos)

lemma arrival_odd (large : H1) {k p : ℕ} (hp : p.Prime) (hd : p ∣ a (k+5))
    (hf : ∀ x ∈ terms k, ¬ p ∣ x) : Odd (a (k+5)) := by
  obtain ⟨r,hr,_,he,_,_⟩ := introduction hp hd hf
  have hr' : r ≠ 2 := by
    intro h
    have := large k p hp hd hf
    rw [he,h] at this
    exact (lt_irrefl _ this)
  have hp' : p ≠ 2 := by
    intro e
    subst p
    exact hf 2 (included (Nat.zero_le k) (by decide)) dvd_rfl
  rw [he]
  exact (hr.odd_of_ne_two hr').mul (hp.odd_of_ne_two hp')

lemma arrival_return {k p : ℕ} (hp : p.Prime) (hd : p ∣ a (k+5))
    (hf : ∀ x ∈ terms k, ¬ p ∣ x) (h : (a (k+8)).Prime) : a (k+8) = p := by
  obtain ⟨r,hr,hrm,he,_,_⟩ := introduction hp hd hf
  have d : a (k+8) ∣ a (k+5) := prime_link (k:=k+3) h
  rw [he] at d
  rcases h.dvd_mul.mp d with d|d
  · have eq := (Nat.dvd_prime hr).mp d |>.resolve_left h.ne_one
    have hm : a (k+8) ∈ terms (k+3) := eq.symm ▸ included (show k ≤ k+3 by omega) hrm
    exact ((valid_next (k+3)).2.1 hm).elim
  · exact (Nat.dvd_prime hp).mp d |>.resolve_left h.ne_one

private lemma bracket {m : ℕ} (hl : 63 ≤ m) (ho : Odd m) :
    ∃ p : ℕ, 31 ≤ p ∧ p.Prime ∧ 2*p < m ∧
      ∀ q : ℕ, q.Prime → p < q → m < 2*q := by
  let s := (Finset.range m).filter fun p => p.Prime ∧ 2*p < m
  have h31 : 31 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by decide,by omega⟩
  have hne : s.Nonempty := ⟨31,h31⟩
  let p := s.max' hne
  have hp : p.Prime ∧ 2*p < m := (Finset.mem_filter.mp (s.max'_mem hne)).2
  refine ⟨p,Finset.le_max' s _ h31,hp.1,hp.2,?_⟩
  intro q hq hgt
  by_contra h
  have := Nat.odd_iff.mp ho
  have hm : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq,by omega⟩
  exact (not_le_of_gt hgt) (Finset.le_max' s _ hm)

lemma composite_coverage (bands : H2) {k : ℕ} (hk : 56 ≤ k)
    {m : ℕ} (hm : 1 < m) (ho : Odd m) (hc : ¬ m.Prime)
    (past : ∀ p : ℕ, 31 ≤ p → p.Prime → 2*p < m → ∃ x ∈ terms k, p ∣ x) :
    m ∈ terms k := by
  by_cases h : m < 63
  · exact small hk hm h ho hc
  obtain ⟨p,h31,hp,hlt,hq⟩ := bracket (le_of_not_gt h) ho
  obtain ⟨x,hx,hd⟩ := past p h31 hp hlt
  obtain ⟨i,hi,hu,rfl⟩ := mem_terms_iff.mp hx
  rcases first_factor hi hp hd with h0|⟨j,hj,hdiv,hf⟩
  · simp [terms] at h0
    omega
  · exact included (by omega : j ≤ k) (bands j p h31 hp hdiv hf m hlt ho hc hq)

private lemma first_factors_played {x p : ℕ} (hx : x ∈ terms 56)
    (hp : p.Prime) (hd : p ∣ x) : p ∈ terms 56 := by
  have hall : (terms 56).all (fun n => decide (n ∣ Nat.factorial 29)) = true := by
    rw [first_entries]
    decide +kernel
  have hdiv : x ∣ Nat.factorial 29 :=
    of_decide_eq_true (List.all_eq_true.mp hall x hx)
  have bound := hp.dvd_factorial.mp (hd.trans hdiv)
  have tab : ∀ q : Fin 30, q.val.Prime → q.val ∈ terms 56 := by
    rw [first_entries]
    decide +kernel
  exact tab ⟨p,by omega⟩ hp

/-- At a first arrival the new prime itself is always eligible three steps
later. Under the band condition, if that step is odd it must be the prime. -/
lemma return_of_odd (bands : H2) {k p : ℕ} (hk : 56 ≤ k) (hp : p.Prime)
    (hd : p ∣ a (k+5)) (hf : ∀ x ∈ terms k, ¬ p ∣ x) (ho : Odd (a (k+8))) :
    a (k+8) = p := by
  have nc : Nat.Coprime (a (k+5)) (a (k+7) * a (k+6)) := by
    obtain ⟨_,_,_,_,_,c,d⟩ := terms_valid (k+3)
    obtain ⟨e,f,g⟩ := terms_front (k+3)
    rw [e,g] at c
    rw [f,g] at d
    exact c.symm.mul_right d.symm
  have hnew : p ∉ terms (k+3) := by
    intro hm
    obtain ⟨i,hi,hu,eq⟩ := mem_terms_iff.mp hm
    by_cases h : i ≤ k+4
    · exact hf _ (prefix_mem hi h) (by rw [eq])
    have hn := hp.coprime_iff_not_dvd.mp (nc.of_dvd_left hd)
    rcases (show i=k+5 ∨ i=k+6 ∨ i=k+7 by omega) with e|e|e
    · subst i
      obtain ⟨r,hr,_,hprod,_,_⟩ := introduction hp hd hf
      have hlt : p < r*p := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt hp.pos
      omega
    · subst i
      exact hn (eq ▸ dvd_mul_left _ _)
    · subst i
      exact hn (eq ▸ dvd_mul_right _ _)
  have bound : a (k+8) ≤ p := greedy (k:=k+3) hp.pos hnew
    (by change 1 < Nat.gcd p (a (k+5));rw [Nat.gcd_eq_left hd];exact hp.one_lt)
    (nc.of_dvd_left hd)
  apply arrival_return hp hd hf
  by_contra hc
  obtain ⟨hx,hn,hg,_⟩ := valid_next (k+3)
  apply hn
  apply composite_coverage bands (by omega) (hg.trans_le (Nat.gcd_le_left _ hx)) ho hc
  intro q _ hq hlt
  change 2*q < a (k+8) at hlt
  obtain ⟨x,hm,hdq⟩ := earlier_factor hp hd hf hq (by omega)
  exact ⟨x,included (by omega : k ≤ k+3) hm,hdq⟩

lemma prime_coverage (large : H1) (bands : H2) {k p : ℕ} (hk : 56 ≤ k)
    (he : Even (a (k+2))) (prev : ∀ b : ℕ, 1 ≤ b → 3*b ≤ k+5 → Even (a (3*b-1)))
    (hp : p.Prime) (hd : p ∣ a (k+2)) : p ∈ terms k := by
  rcases first_factor (by omega : 1 ≤ k+2) hp hd with h|⟨j,hj,hdiv,hf⟩
  · exact included (Nat.zero_le k) h
  by_cases h : j < 56
  · exact included hk (first_factors_played (prefix_mem (by omega) (by omega)) hp hdiv)
  have hodd := arrival_odd large hp hdiv hf
  have hne : j+5 ≠ k+2 := fun e => (Nat.not_even_iff_odd.mpr hodd) (e.symm ▸ he)
  have he' := prev ((j+8)/3) (by omega) (by omega)
  have hc : Nat.Coprime (a (j+8)) (a (j+7)*a (j+6)) := (valid_next (j+3)).2.2.2
  have ho : Odd (a (j+8)) := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    have nd := Nat.prime_two.coprime_iff_not_dvd.mp (hc.of_dvd_left (even_iff_two_dvd.mp ev))
    rcases (show 3*((j+8)/3)-1=j+5 ∨ 3*((j+8)/3)-1=j+6 ∨ 3*((j+8)/3)-1=j+7 by omega)
      with e|e|e
    · rw [e] at he'
      exact Nat.not_even_iff_odd.mpr hodd he'
    · rw [e] at he'
      exact nd (dvd_mul_of_dvd_right (even_iff_two_dvd.mp he') _)
    · rw [e] at he'
      exact nd (dvd_mul_of_dvd_left (even_iff_two_dvd.mp he') _)
  exact mem_terms_iff.mpr ⟨j+8,by omega,by omega,return_of_odd bands (by omega) hp hdiv hf ho⟩

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1.H2 := by
  intro large bands n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ 20
    · exact initial n hn h
    let k := 3*n-6
    have hk : 56 ≤ k := by unfold k;omega
    have prev : ∀ b : ℕ, 1 ≤ b → 3*b ≤ k+5 → Even (a (3*b-1)) :=
      fun b u v => ih b (by unfold k at v;omega) u
    have he := prev (n-1) (by omega) (by unfold k;omega)
    rw [show 3*(n-1)-1 = k+2 by unfold k;omega] at he
    rw [show 3*n-1 = k+5 by unfold k;omega]
    obtain ⟨hx,hnm,hg,_⟩ := valid_next k
    by_contra hn'
    apply hnm
    by_cases hp : (a (k+5)).Prime
    · exact prime_coverage large bands hk he prev hp (prime_link hp)
    · apply composite_coverage bands hk (hg.trans_le (Nat.gcd_le_left _ hx))
        (Nat.not_even_iff_odd.mp hn') hp
      intro p _ hprime hlt
      by_contra! hf
      have := unseen_bound Nat.prime_two (even_iff_two_dvd.mp he) hprime hf
      omega

end OMA.R_oeis_a247225_R1_H2_R3
