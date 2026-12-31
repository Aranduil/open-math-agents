import OMAReductions.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1
-- Reduction of oeis-a364969.R1.H2.R1.H1.R2.H2.R2.H1.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A364969

/-!
# A local return and a count at two kinds of events

In the terminal test of @qtyan0721 (#420458), suppose an address t+2
appears at i. A return to the label at t before i makes it impossible
for t to cause any extra charge. The remaining count is exactly the
number of labels whose last visit at the cut was even and whose
current rank is odd and maps to x. Test this profile only on crossing
the threshold or on creating a new terminal. We use the rank lemmas
from the parent reductions, including work by @ordinarybob.
-/
namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1
open scoped Classical
open Finset OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R1 (bounds rank_monotone rank_step read_even)
open OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1 (rank_at odd_witness)

/-- A local return before the address appears. -/
def H1 : Prop :=
  ∀ t i : ℕ, 2 ≤ t → t%2=0 → a (t+1)%2=1 → 3 ≤ a (t+2) →
    1 ≤ i → a i = t+2 → (pre t).count (a t) < (pre (i-1)).count (a t)

/-- At the threshold and at subsequent births, count labels at the cut n-2.
The test on y uses only its rank and the parity of its last visit. -/
def H2 : Prop :=
  ∀ n x : ℕ, 3 ≤ x → x^2 ≤ (pre n).count x → a n=x →
    ((pre n).count x=x^2 ∨ (n%2=0 ∧ a (n-1)%2=1)) →
    let R := ((Ico 1 (n+1)).filter fun i => i%2=1 ∧ a i=x).card
    let U := (Icc 1 (n-2)).filter fun y =>
      let r := (pre (n-2)).count y
      r%2=1 ∧ a r=x ∧ ∃ t, 2 ≤ t ∧ t ≤ n-2 ∧ t%2=0 ∧ a t=y ∧ (pre t).count y=r
    4*x*U.card ≤ (x - a x) * ((pre n).count x + R)

lemma unpack {n x s : ℕ} (hx : 3 ≤ x)
    (h : s ∈ ((Ico 1 n).filter fun i => i%2=1 ∧ a i%2=1 ∧ a (a i)=x).filter
      fun i => (pre (n-2)).count (a (i-1))=a i) :
    3 ≤ s ∧ s < n ∧ s%2=1 ∧ a s%2=1 ∧ a (a s)=x ∧
    (pre (n-2)).count (a (s-1))=a s ∧
    (pre (s-1)).count (a (s-1))=a s ∧ a (s+1)=x := by
  simp only [mem_filter,mem_Ico] at h
  obtain ⟨⟨⟨l,u⟩,o,r,e⟩,t⟩ := h
  have ns : s ≠ 1 := by
    intro he
    rw [he] at e
    have : a (a 1)=1 := by decide
    omega
  exact ⟨by omega,u,o,r,e,t,(rank_at (by omega) o).symm,
    (read_even (by omega : 0 < s) (by omega)).trans e⟩

lemma profile (n x : ℕ) (hx : 3 ≤ x) :
    let Z := ((Ico 1 n).filter fun i => i%2=1 ∧ a i%2=1 ∧ a (a i)=x).filter
      fun i => (pre (n-2)).count (a (i-1))=a i
    let U := (Icc 1 (n-2)).filter fun y =>
      let r := (pre (n-2)).count y
      r%2=1 ∧ a r=x ∧ ∃ t, 2 ≤ t ∧ t ≤ n-2 ∧ t%2=0 ∧ a t=y ∧ (pre t).count y=r
    Z.card=U.card := by
  intro Z U
  apply card_bij (fun s _ => a (s-1))
  · intro s hs
    obtain ⟨l,u,o,r,e,f,g,_⟩ := unpack hx hs
    apply mem_filter.mpr
    have := bounds (s-1) (by omega)
    refine ⟨mem_Icc.mpr (by omega),?_⟩
    dsimp only
    rw [f]
    exact ⟨r,e,s-1,by omega,by omega,by omega,rfl,g⟩
  · have uniq {s t : ℕ} (hs : s ∈ Z) (ht : t ∈ Z)
        (h : a (s-1)=a (t-1)) (lt : s < t) : False := by
      obtain ⟨l,_,_,_,_,f,g,_⟩ := unpack hx hs
      obtain ⟨ll,uu,_⟩ := unpack hx ht
      have v : (pre (s-1)).count (a (s-1)) ≤ (pre (t-2)).count (a (s-1)) :=
        rank_monotone _ (by omega : s-1 ≤ t-2)
      have w : (pre (t-2+1)).count (a (s-1)) ≤ (pre (n-2)).count (a (s-1)) :=
        rank_monotone _ (by omega : t-2+1 ≤ n-2)
      rw [rank_step,show t-2+1=t-1 by omega,if_pos h.symm] at w
      omega
    intro s hs t ht e
    rcases lt_trichotomy s t with h|h|h
    · exact (uniq hs ht e h).elim
    · exact h
    · exact (uniq ht hs e.symm h).elim
  · intro y hy
    obtain ⟨_,o,e,t,l,u,ev,rfl,h⟩ := mem_filter.mp hy
    have r : a (t+1)=(pre (n-2)).count (a t) := by
      have := rank_at (show 3 ≤ t+1 by omega) (by omega)
      rw [Nat.add_sub_cancel] at this
      exact this.trans h
    refine ⟨t+1,?_,by rw [Nat.add_sub_cancel]⟩
    simp only [Z,mem_filter,mem_Ico,Nat.add_sub_cancel,r]
    exact ⟨⟨⟨by omega,by omega⟩,by omega,o,e⟩,trivial⟩

/-- Between critical events the terminal set can only shrink.
The odd count and the total count are nondecreasing. -/
lemma atCuts (h2 : H2) (x : ℕ) (hx : 3 ≤ x) :
    let R := fun n : ℕ => ((Ico 1 (n+1)).filter fun i => i%2=1 ∧ a i=x).card
    let Z := fun n : ℕ => ((Ico 1 n).filter fun i => i%2=1 ∧ a i%2=1 ∧ a (a i)=x).filter
      fun i => (pre (n-2)).count (a (i-1))=a i
    ∀ n, x^2 ≤ (pre n).count x →
      4*x*(Z n).card ≤ (x-a x)*((pre n).count x+R n) := by
  intro R Z n
  induction n with
  | zero =>
    intro h
    change x^2 ≤ 0 at h
    nlinarith
  | succ n ih =>
    intro h
    by_cases critical : a (n+1)=x ∧
        ((pre (n+1)).count x=x^2 ∨ ((n+1)%2=0 ∧ a (n+1-1)%2=1))
    · have eq := profile (n+1) x hx
      dsimp only at eq
      change (Z (n+1)).card = _ at eq
      rw [eq]
      exact h2 _ _ hx h critical.1 critical.2
    have old : x^2 ≤ (pre n).count x := by
      by_contra! l
      rw [rank_step] at h
      by_cases e : a (n+1)=x
      · rw [if_pos e] at h
        exact critical ⟨e, Or.inl (by rw [rank_step,if_pos e]; omega)⟩
      rw [if_neg e] at h
      omega
    have sub : Z (n+1) ⊆ Z n := by
      intro s hs
      obtain ⟨l,u,o,r,e,hf,hg,lab⟩ := unpack hx hs
      have lt : s < n := by
        by_contra! ns
        have eq : s=n := by omega
        subst s
        exact critical ⟨lab,Or.inr ⟨by omega,by simpa using r⟩⟩
      have lo : (pre (s-1)).count (a (s-1)) ≤ (pre (n-2)).count (a (s-1)) :=
        rank_monotone _ (by omega : s-1 ≤ n-2)
      have hi : (pre (n-2)).count (a (s-1)) ≤ (pre (n+1-2)).count (a (s-1)) :=
        rank_monotone _ (by omega : n-2 ≤ n+1-2)
      exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt⟩,o,r,e⟩,by omega⟩
    have up : R n ≤ R (n+1) := by
      apply card_le_card
      intro j hj
      simp only [mem_filter,mem_Ico] at hj ⊢
      exact ⟨⟨hj.1.1,by omega⟩,hj.2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans ((ih old).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add (rank_monotone _ (Nat.le_succ _)) up)))

theorem main : H1 → H2 →
    OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 n x hx big R L Z C
  have sub : C ⊆ Z.image (fun s => s+1) := by
    intro j hj
    obtain ⟨hj,_,_,s,hs,_,e⟩ := mem_filter.mp hj
    rcases e with e|seen
    · exact mem_image.mpr ⟨s,hs,e.symm⟩
    obtain ⟨i,ip,iu,_,hi⟩ := odd_witness seen
    obtain ⟨sl,su,so,r,_,f,g,lab⟩ := unpack hx hs
    have jn := (mem_Ico.mp hj).2
    have E : s-1+2=s+1 := by omega
    have ret := h1 (s-1) i (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)])
      (by rw [E,lab]; exact hx) ip (by rw [E]; exact hi)
    have mv : (pre (i-1)).count (a (s-1)) ≤ (pre (n-2)).count (a (s-1)) :=
      rank_monotone _ (by omega : i-1 ≤ n-2)
    omega
  have le : C.card ≤ Z.card := (card_le_card sub).trans card_image_le
  exact (Nat.mul_le_mul_left _ le).trans (atCuts h2 x hx n big)

end OMA.R_oeis_a364969_R1_H2_R1_H1_R2_H2_R2_H1_R1_H1_R1
