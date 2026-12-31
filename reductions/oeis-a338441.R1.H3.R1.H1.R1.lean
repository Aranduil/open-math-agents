import OMAReductions.R_oeis_a338441_R1_H3_R1

-- Reduction oeis-a338441.R1.H3.R1.H1.R1 of step oeis-a338441.R1.H3.R1.H1
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a338441_R1_H3_R1_H1_R1

open OMA.S_oeis_a338441

/-!
# Predicting coprime cuts from the past

After a prefix ending at x, let t be x divided by the gcd of the last
three terms. Let z be x divided by the gcd of the last two. Both numbers
are available before the next choice. The next two values are t,z with
a coprime cut after z if and only if t,z are different and neither has
already appeared. A prime z need not be appearing as a factor for the
first time. The counting argument below uses old and new primes alike.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/oeis-a338441.R2.lean#L14-L150 (via LTS Wiki)
-- Credit: @YhuiYin
-- Source: https://oeis.org/A338441
section
theorem sfProduct {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hp := h p (Finset.mem_insert_self ..)
    have hs : ∀ a ∈ s, Nat.Prime a := fun a ha => h _ (Finset.mem_insert_of_mem ha)
    have he := ih hs
    rw [Finset.prod_insert hn, Nat.squarefree_mul_iff]
    refine ⟨hp.coprime_iff_not_dvd.mpr (fun hd => hn ?_), hp.squarefree, he⟩
    have hx := Nat.mem_primeFactors.mpr ⟨hp,hd,he.ne_zero⟩
    rwa [Nat.primeFactors_prod hs] at hx

theorem stepExist (b : ℕ → ℕ) (i : ℕ) (hi : 0 < i) :
    ∃ v : ℕ, Squarefree v ∧ (∀ j < i, b j ≠ v) ∧
    ∀ p ∈ (b (i-1)).primeFactors,
      (p ∈ v.primeFactors ↔ ¬ (3 ≤ i ∧ p ∈ (b (i-2)).primeFactors ∧ p ∈ (b (i-3)).primeFactors)) := by
  let S := (b (i-1)).primeFactors.filter fun p =>
    ¬ (3 ≤ i ∧ p ∈ (b (i-2)).primeFactors ∧ p ∈ (b (i-3)).primeFactors)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes ((Finset.range i).sup b + 1)
  have no (j : ℕ) (hj : j < i) : q ∉ (b j).primeFactors := by
    intro H
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp H).2.2)
      (Nat.dvd_of_mem_primeFactors H)
    have hs : b j ≤ (Finset.range i).sup b := Finset.le_sup (Finset.mem_range.mpr hj)
    omega
  have allP : ∀ p ∈ insert q S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hprime
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  refine ⟨_, sfProduct allP, ?_, ?_⟩
  · intro j hj e
    apply no j hj
    rw [e, Nat.primeFactors_prod allP]
    exact Finset.mem_insert_self ..
  · intro p hp
    have ne : p ≠ q := by rintro rfl; exact no _ (by omega) hp
    rw [Nat.primeFactors_prod allP]
    simp [ne, S, hp]
end

section
theorem greedyBound {f : ℕ → ℕ} (hf : IsLexMin f) {n v : ℕ}
    (hv : Squarefree v) (hu : ∀ j < n, f j ≠ v)
    (hc : 0 < n → ∀ p ∈ (f (n-1)).primeFactors, (p ∈ v.primeFactors ↔ p ∈ (f n).primeFactors)) :
    f n ≤ v := by
  classical
  let I : (i : ℕ) → ((j : ℕ) → j < i → ℕ) → ℕ :=
    fun i z => if h : n < i then
      Classical.choose (stepExist (fun j => if hj : j < i then z j hj else 0) i (by omega))
      else if i = n then v else f i
  let g := Nat.strongRec (motive := fun _ => ℕ) I
  have front (i : ℕ) (hi : i < n) : g i = f i := by
    change Nat.strongRec (motive := fun _ => ℕ) I i = _
    rw [Nat.strongRec_eq]
    simp [I, not_lt.mpr (le_of_lt hi), ne_of_lt hi]
  have mid : g n = v := by
    change Nat.strongRec (motive := fun _ => ℕ) I n = _
    rw [Nat.strongRec_eq]
    simp [I]
  have aft (i : ℕ) (hi : n < i) :
      Squarefree (g i) ∧ (∀ j < i, g j ≠ g i) ∧
        ∀ p ∈ (g (i-1)).primeFactors, (p ∈ (g i).primeFactors ↔
          ¬(3 ≤ i ∧ p ∈ (g (i-2)).primeFactors ∧ p ∈ (g (i-3)).primeFactors)) := by
    let b := fun j => if j < i then g j else 0
    have e : g i = Classical.choose (stepExist b i (by omega)) := by
      change Nat.strongRec (motive := fun _ => ℕ) I i = _
      rw [Nat.strongRec_eq]
      dsimp only [I]
      rw [dif_pos hi]
    have H := Classical.choose_spec (stepExist b i (by omega))
    rw [← e] at H
    refine ⟨H.1, fun j hj => ?_, ?_⟩
    · simpa [b,hj] using H.2.1 j hj
    · simpa [b, show i-1 < i by omega, show i-2 < i by omega, show i-3 < i by omega] using H.2.2
  have sf (i : ℕ) : Squarefree (g i) := by
    rcases lt_trichotomy i n with hi|rfl|hi
    · rw [front _ hi]; exact hf.1.2.1 i
    · rw [mid]; exact hv
    · exact (aft _ hi).1
  have inj (i j : ℕ) (h : i < j) : g i ≠ g j := by
    rcases lt_trichotomy j n with hj|rfl|hj
    · rw [front j hj, front i (by omega)]
      exact hf.1.1.ne (ne_of_lt h)
    · rw [mid, front i h]; exact hu i h
    · exact (aft _ hj).2.1 _ h
  have val : Valid g := by
    refine ⟨fun i j e => le_antisymm (le_of_not_gt fun h => inj j i h e.symm)
      (le_of_not_gt fun h => inj i j h e),sf,?_⟩
    intro p hp s hs hprev
    have mem (i : ℕ) : p ∈ (g i).primeFactors ↔ p ∣ g i := by
      simp [Nat.mem_primeFactors,hp,(sf i).ne_zero]
    have carry (i : ℕ) (h : s < i) (hi3 : i ≤ s+3) (h1 : p ∣ g (i-1)) (h2 : i = s+3 → p ∣ g (s+1)) :
        p ∣ g i ↔ i ≤ s+2 := by
      by_cases hi : i ≤ n
      · have hs' := hs
        rw [front s (by omega)] at hs'
        have hp' : s = 0 ∨ ¬ p ∣ f (s-1) := by
          rw [front (s-1) (by omega)] at hprev
          exact hprev
        have hr := hf.1.2.2 p hp s hs' hp'
        have eq : p ∣ g i ↔ p ∣ f i := by
          rcases hi.eq_or_lt with rfl|hlt
          · rw [← mem,mid,hc (by omega) p (by rw [← front (i-1) (by omega),mem]; exact h1)]
            simp [Nat.mem_primeFactors,hp,(hf.1.2.1 i).ne_zero]
          · rw [front i hlt]
        rw [eq]
        rcases show i = s+1 ∨ i = s+2 ∨ i = s+3 by omega with rfl|rfl|rfl
        · exact iff_of_true hr.1 (by omega)
        · exact iff_of_true hr.2.1 (by omega)
        · exact iff_of_false hr.2.2 (by omega)
      · rw [← mem, (aft _ (by omega)).2.2 p ((mem _).mpr h1),mem,mem]
        rcases show i = s+1 ∨ i = s+2 ∨ i = s+3 by omega with rfl|rfl|rfl
        · rw [show s+1-2=s-1 by omega]; exact iff_of_true (fun z => hprev.resolve_left (by omega) z.2.1) (by omega)
        · rw [show s+2-3=s-1 by omega]; exact iff_of_true (fun z => hprev.resolve_left (by omega) z.2.2) (by omega)
        · rw [show s+3-3=s by omega,show s+3-2=s+1 by omega]; exact iff_of_false (fun z => z ⟨by omega,h2 rfl,hs⟩) (by omega)
    have h1 := (carry (s+1) (by omega) (by omega) (by simpa using hs) (by omega)).mpr (by omega)
    have h2 := (carry (s+2) (by omega) (by omega) (by simpa using h1) (by omega)).mpr (by omega)
    exact ⟨h1,h2,fun he => (by omega : ¬ s+3 ≤ s+2)
      ((carry (s+3) (by omega) (by omega) (by simpa using h2) (fun _ => h1)).mp he)⟩
  exact le_of_not_gt (fun e => hf.2 g val ⟨n,front,by rwa [mid]⟩)
end

section
variable {f : ℕ → ℕ} {i j p q : ℕ}

theorem earlier (hf : IsLexMin f) (_hi : 0 < i) {v : ℕ} (hv : Squarefree v)
    (lt : v < f i)
    (eqv : ∀ t : ℕ, Nat.Prime t → t ∣ f (i-1) → (t ∣ v ↔ t ∣ f i)) :
    ∃ j < i, f j = v := by
  by_contra! no
  refine (Nat.not_le_of_lt lt) (greedyBound hf hv no ?_)
  intro _ t ht
  have h := Nat.prime_of_mem_primeFactors ht
  simp [Nat.mem_primeFactors,h,hv.ne_zero,(hf.1.2.1 i).ne_zero,eqv t h (Nat.dvd_of_mem_primeFactors ht)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/oeis-a338441.R2.lean#L177-L184 (via LTS Wiki)
theorem noFour (hf : Valid f) (hp : p.Prime) (a : p ∣ f i) (b : p ∣ f (i+1))
    (c : p ∣ f (i+2)) : ¬ p ∣ f (i+3) := by
  induction i with
  | zero => exact (hf.2.2 _ hp 0 a (.inl rfl)).2.2
  | succ i ih =>
    by_cases he : p ∣ f i
    · exact (ih he a b c).elim
    exact (hf.2.2 _ hp (i+1) a (.inr he)).2.2
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/oeis-a338441.R2.lean#L344-L353 (via LTS Wiki)
theorem subsetDiv {d v : ℕ} (hs : Squarefree d)
    (incl : ∀ p, Nat.Prime p → p ∣ d → p ∣ v) : d ∣ v := by
  by_cases he : v = 0
  · simp [he]
  have sub : d.primeFactors ⊆ v.primeFactors := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨h,incl p h (Nat.dvd_of_mem_primeFactors hp),he⟩
  have hd := (Nat.prod_primeFactors_dvd_iff he).mpr sub
  rwa [Nat.prod_primeFactors_of_squarefree hs] at hd

section
variable {f : ℕ → ℕ}

lemma remove_gcd {x y p : ℕ} (hx : Squarefree x) (hp : p.Prime) :
    p ∣ x / x.gcd y ↔ p ∣ x ∧ ¬ p ∣ y := by
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hc := (Nat.squarefree_mul_iff.mp (he.symm ▸ hx : Squarefree (x / x.gcd y * x.gcd y))).1
  constructor
  · intro h
    have hd := dvd_trans h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y))
    refine ⟨hd, fun hy => hp.not_dvd_one ?_⟩
    have h' := Nat.dvd_gcd h (Nat.dvd_gcd hd hy)
    rwa [hc.gcd_eq_one] at h'
  · rintro ⟨h, hn⟩
    exact (hp.dvd_mul.mp (show p ∣ x / x.gcd y * x.gcd y by rwa [he])).resolve_right
      fun hd => hn (dvd_trans hd (Nat.gcd_dvd_right _ _))

lemma two_overlap (hf : Valid f) (i : ℕ) :
    f (i+2) / (f (i+2)).gcd ((f (i+1)).gcd (f i)) = (f (i+2)).gcd (f (i+3)) := by
  have h (p : ℕ) (hp : p.Prime) :
      p ∣ f (i+2) / (f (i+2)).gcd ((f (i+1)).gcd (f i)) ↔
      p ∣ (f (i+2)).gcd (f (i+3)) := by
    rw [remove_gcd (hf.2.1 _) hp, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      by_cases h1 : p ∣ f (i+1)
      · exact (hf.2.2 _ hp (i+1) h1 (.inr fun h0 => hn ⟨h1, h0⟩)).2.1
      · exact (hf.2.2 _ hp (i+2) hx (.inr h1)).1
    · rintro ⟨hx, hn⟩
      exact ⟨hx, fun h => noFour hf hp h.2 h.1 hx hn⟩
  apply Nat.dvd_antisymm
  · exact subsetDiv (Squarefree.squarefree_of_dvd
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (hf.2.1 _)) fun p hp => (h p hp).mp
  · exact subsetDiv (Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ _) (hf.2.1 _))
      fun p hp => (h p hp).mpr

lemma three_overlap (hf : Valid f) (i : ℕ) :
    f (i+1) / (f (i+1)).gcd (f i) =
      ((f (i+1)).gcd (f (i+2))).gcd (f (i+3)) := by
  have h (p : ℕ) (hp : p.Prime) :
      p ∣ f (i+1) / (f (i+1)).gcd (f i) ↔
      p ∣ ((f (i+1)).gcd (f (i+2))).gcd (f (i+3)) := by
    rw [remove_gcd (hf.2.1 _) hp, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨hx, hn⟩
      have hb := hf.2.2 _ hp (i+1) hx (.inr hn)
      exact ⟨⟨hx, hb.1⟩, hb.2.1⟩
    · rintro ⟨⟨h1,h2⟩, h3⟩
      exact ⟨h1, fun h0 => noFour hf hp h0 h1 h2 h3⟩
  apply Nat.dvd_antisymm
  · exact subsetDiv (Squarefree.squarefree_of_dvd
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (hf.2.1 _)) fun p hp => (h p hp).mp
  · exact subsetDiv (Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right _ _) (hf.2.1 _))
      fun p hp => (h p hp).mpr

lemma cut_chain (hf : Valid f) (i : ℕ) :
    (f (i+2)).Coprime (f (i+3)) ↔ f (i+2) ∣ f (i+1) ∧ f (i+1) ∣ f i := by
  constructor
  · intro h
    have contra (p) (hp : Nat.Prime p) (h2 : p ∣ f (i+2)) (h3 : p ∣ f (i+3)) : False := by
      have hu := Nat.dvd_gcd h2 h3
      rw [h.gcd_eq_one] at hu
      exact hp.not_dvd_one hu
    constructor
    · refine subsetDiv (hf.2.1 _) fun p hp h2 => ?_
      by_contra hn
      exact contra p hp h2 (hf.2.2 p hp (i+2) h2 (.inr hn)).1
    · refine subsetDiv (hf.2.1 _) fun p hp h1 => ?_
      by_contra hn
      have hb := hf.2.2 p hp (i+1) h1 (.inr hn)
      exact contra p hp hb.1 hb.2.1
  · rintro ⟨ha, hb⟩
    refine Nat.coprime_of_dvd fun p hp h2 => ?_
    exact noFour hf hp (dvd_trans h2 (dvd_trans ha hb)) (dvd_trans h2 ha) h2

/-- If the primes that must carry over form an unused value, the least
sequence chooses exactly that value. -/
lemma forced (hf : IsLexMin f) (n v : ℕ) (eq : v = (f n).gcd (f (n+1)))
    (hu : ∀ j ≤ n, f j ≠ v) : f (n+1) = v := by
  subst v
  have hv := Nat.gcd_dvd_right (f n) (f (n+1))
  refine le_antisymm ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero (hf.1.2.1 _).ne_zero) hv)
  by_contra! lt
  obtain ⟨j, hj, he⟩ := earlier hf (by omega : 0 < n+1)
    (Squarefree.squarefree_of_dvd hv (hf.1.2.1 _)) lt (by
      intro p _ hd
      exact ⟨fun h => dvd_trans h hv, fun h => Nat.dvd_gcd hd h⟩)
  exact hu j (by omega) he

/-- Test a future cut by inspecting the prefix through index i+2. -/
theorem prefix_criterion (hf : IsLexMin f) (i : ℕ) :
    let t := f (i+2) / (f (i+2)).gcd ((f (i+1)).gcd (f i))
    let z := f (i+2) / (f (i+2)).gcd (f (i+1))
    (f (i+4)).Coprime (f (i+5)) ↔
      t ≠ z ∧ (∀ j ≤ i+2, f j ≠ t) ∧ (∀ j ≤ i+2, f j ≠ z) := by
  intro t z
  have ht : t = (f (i+2)).gcd (f (i+3)) := two_overlap hf.1 i
  have hz : z = ((f (i+2)).gcd (f (i+3))).gcd (f (i+4)) := three_overlap hf.1 (i+1)
  rw [cut_chain hf.1 (i+2)]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.gcd_eq_right h2] at ht hz
    rw [Nat.gcd_eq_right h1] at hz
    rw [ht, hz]
    exact ⟨fun e => by have := hf.1.1 e; omega,
      fun j hj e => by have := hf.1.1 e; omega,
      fun j hj e => by have := hf.1.1 e; omega⟩
  · rintro ⟨hne, htu, hzu⟩
    have e := forced hf (i+2) t ht htu
    have h2 : f (i+3) ∣ f (i+2) := Nat.gcd_eq_right_iff_dvd.mp (ht.symm.trans e.symm)
    rw [Nat.gcd_eq_right h2] at hz
    have hzu' (j) (hj : j ≤ i+3) : f j ≠ z := by
      rcases eq_or_lt_of_le hj with rfl | hl
      · exact fun h => hne (e.symm.trans h)
      · exact hzu j (by omega)
    have h := forced hf (i+3) z hz hzu'
    exact ⟨Nat.gcd_eq_right_iff_dvd.mp (hz.symm.trans h.symm), h2⟩

lemma terminal_value (hf : Valid f) (i : ℕ) (hc : (f (i+4)).Coprime (f (i+5))) :
    f (i+4) = f (i+2) / (f (i+2)).gcd (f (i+1)) := by
  obtain ⟨h1,h2⟩ := (cut_chain hf (i+2)).mp hc
  exact (three_overlap hf (i+1)).symm ▸ (by rw [Nat.gcd_eq_right h2, Nat.gcd_eq_right h1])

/-- Among the eligible starts, subtraction of the blocked ones counts
prime endings exactly. All ranges here begin at zero. The offset to the
start is two, and to its possible terminal value is four. -/
theorem count_endings (hf : IsLexMin f) (n : ℕ) :
    let T (i : ℕ) := f (i+2) / (f (i+2)).gcd ((f (i+1)).gcd (f i))
    let Z (i : ℕ) := f (i+2) / (f (i+2)).gcd (f (i+1))
    let A (n : ℕ) := (Finset.range n).filter (fun i => (Z i).Prime ∧
      T i ≠ Z i ∧ f (i+2) ≠ T i ∧ ∀ j ≤ i+2, f j ≠ Z i)
    let B (n : ℕ) := (A n).filter (fun i => ∃ j ≤ i+2, f j = T i)
    ((Finset.range n).filter (fun i => (f (i+4)).Prime ∧
      (f (i+4)).Coprime (f (i+5)))).card + (B n).card = (A n).card := by
  intro T Z A B
  have he : (Finset.range n).filter (fun i => (f (i+4)).Prime ∧
      (f (i+4)).Coprime (f (i+5))) =
      (A n).filter (fun i => ¬ ∃ j ≤ i+2, f j = T i) := by
    ext i
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hp, hc⟩
      obtain ⟨hne, ht, hz⟩ := (prefix_criterion hf i).mp hc
      rw [terminal_value hf.1 i hc] at hp
      refine ⟨⟨hi, hp, hne, ht _ le_rfl, hz⟩, ?_⟩
      rintro ⟨j, hj, h⟩
      exact ht j hj h
    · rintro ⟨⟨hi, hp, hne, _, hz⟩, ht⟩
      have hc := (prefix_criterion hf i).mpr
        ⟨hne, fun j hj h => ht ⟨j, hj, h⟩, hz⟩
      refine ⟨hi, ?_, hc⟩
      rw [terminal_value hf.1 i hc]
      exact hp
  rw [he, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (s := A n) (fun i => ∃ j ≤ i+2, f j = T i)

end

/-- Eligible starts keep occurring. Both quotient drops must be strict.
Only Z is checked for use before the current term. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → IsLexMin f →
    let T (i : ℕ) := f (i+2) / (f (i+2)).gcd ((f (i+1)).gcd (f i))
    let Z (i : ℕ) := f (i+2) / (f (i+2)).gcd (f (i+1))
    let A (n : ℕ) := (Finset.range n).filter (fun i => (Z i).Prime ∧
      T i ≠ Z i ∧ f (i+2) ≠ T i ∧ ∀ j ≤ i+2, f j ≠ Z i)
    ∀ m : ℕ, ∃ n : ℕ, m < (A n).card

/-- On arbitrarily long prefixes the blocked fraction stays below one
by at least 1/C, written without division. This is a sufficient quantitative
hypothesis. The cut criterion and counting identity do not assume it. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → IsLexMin f →
    let T (i : ℕ) := f (i+2) / (f (i+2)).gcd ((f (i+1)).gcd (f i))
    let Z (i : ℕ) := f (i+2) / (f (i+2)).gcd (f (i+1))
    let A (n : ℕ) := (Finset.range n).filter (fun i => (Z i).Prime ∧
      T i ≠ Z i ∧ f (i+2) ≠ T i ∧ ∀ j ≤ i+2, f j ≠ Z i)
    let B (n : ℕ) := (A n).filter (fun i => ∃ j ≤ i+2, f j = T i)
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, ∃ n ≥ m,
      (A n).card + C * (B n).card ≤ C * (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a338441_R1_H3_R1.H1 := by
  intro ho hb f h0 hf N
  let T (i : ℕ) := f (i+2) / (f (i+2)).gcd ((f (i+1)).gcd (f i))
  let Z (i : ℕ) := f (i+2) / (f (i+2)).gcd (f (i+1))
  let A (n : ℕ) := (Finset.range n).filter (fun i => (Z i).Prime ∧
    T i ≠ Z i ∧ f (i+2) ≠ T i ∧ ∀ j ≤ i+2, f j ≠ Z i)
  let B (n : ℕ) := (A n).filter (fun i => ∃ j ≤ i+2, f j = T i)
  have hfin := (Set.finite_Iic N).preimage hf.1.1.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨C, _, hC⟩ := hb f h0 hf
  obtain ⟨k, hk⟩ := ho f h0 hf (C * (M + N + 1))
  obtain ⟨n, hn, hn'⟩ := hC k
  have hm : A k ⊆ A n :=
    Finset.filter_subset_filter _ (Finset.range_mono hn)
  let E := (Finset.range n).filter fun i => (f (i+4)).Prime ∧ (f (i+4)).Coprime (f (i+5))
  have he : E.card + (B n).card = (A n).card := count_endings hf n
  have he' : (A n).card ≤ C * E.card := by
    change (A n).card + C * (B n).card ≤ C * (A n).card at hn'
    rw [← he, Nat.mul_add] at hn'
    rw [← he]
    exact Nat.le_of_add_le_add_right hn'
  have many : M + N + 1 < E.card := by
    by_contra! h
    exact hk.not_ge ((Finset.card_le_card hm).trans (he'.trans (Nat.mul_le_mul_left C h)))
  have ex : ∃ i ∈ E, M + N < i := by
    by_contra! h
    have hs : E ⊆ Finset.range (M + N + 1) :=
      fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (h i hi))
    exact many.not_ge ((Finset.card_le_card hs).trans (Finset.card_range _).le)
  obtain ⟨i, hi, hbig⟩ := ex
  obtain ⟨_, hp, hc⟩ := Finset.mem_filter.mp hi
  refine ⟨i+4, by omega, hc, fun p hpp hd => ?_⟩
  have eq := (hp.dvd_iff_eq hpp.ne_one).mp hd
  rw [← eq]
  by_contra! hu
  have h := hM (show i+4 ∈ f ⁻¹' Set.Iic N from hu)
  omega

end OMA.R_oeis_a338441_R1_H3_R1_H1_R1
