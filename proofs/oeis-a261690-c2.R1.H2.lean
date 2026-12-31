import OMAReductions.R_oeis_a261690_c2_R1

open OMA.S_oeis_a261690_c2 OMA.R_oeis_a261690_c2_R1

/-!
# Even transfer in the Shevelev reduction

Write t = 8j + 2 with j positive, and 6j + 2 = 2^r w with w odd.
Expansion of the odd Collatz steps takes 6t+1 to 3^(r+1) w - 1.
The induction hypotheses link t to both 3^r w - 1 and 3^(r+2) w - 1,
using the indices 2j and t respectively for tripling plus one.

Of the two odd numbers 3^r w and 3^(r+1) w, exactly one is 3 modulo 4.
This gives the last link by an ordinary odd Collatz step.
-/

namespace PathC

def Hits (n : ℕ) : Prop := ∃ i : ℕ, collatz^[i] n = 1

theorem odds (n : ℕ) (h : n % 2 = 1) : Hits n ↔ Hits (3*n+1) := by
  have he : collatz n = 3*n+1 := if_neg (by omega)
  exact (edge n).trans (by rw [he]; rfl)

theorem lift (r z : ℕ) (hz : 0 < z) : Hits (2^r*z-1) ↔ Hits (3^r*z-1) := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    have hp : 0 < 2^r*z := by positivity
    rw [pow_succ',pow_succ, mul_assoc,mul_assoc]
    have h1 : 3*(2*(2^r*z)-1)+1 = 2*(2^r*(3*z)-1) := by
      rw [show 2^r*(3*z)=3*(2^r*z) by ring]
      omega
    calc
      _ ↔ Hits (3*(2*(2^r*z)-1)+1) := odds _ (by omega)
      _ ↔ Hits (2^r*(3*z)-1) := by rw [h1]; exact twice _
      _ ↔ _ := ih _ (by omega)

theorem reduce (t r w : ℕ) (ht : 0 < t) (hw : 0 < w)
    (he : 3*t+2=2^(r+2)*w)
    (prev : ∀ s : ℕ, 0 < s → s < t → (Hits s ↔ Hits (6*s+1))) :
    (Hits t ↔ Hits (6*t+1)) ↔
    (Hits (3^(r+2)*w-1) ↔ Hits (3^(r+1)*w-1)) := by
  have a : Hits t ↔ Hits (3^(r+2)*w-1) := by
    refine Iff.trans ?_ (lift (r+2) w hw)
    rw [← he,show 3*t+2-1=3*t+1 by omega]
    by_cases ho : t%2 = 1
    · exact odds t ho
    · obtain ⟨s,rfl⟩ : ∃ s, t=2*s := ⟨t/2,by omega⟩
      rw [show 3*(2*s)+1=6*s+1 by omega]
      exact (twice s).trans (prev s (by omega) (by omega))
  have b : Hits (6*t+1) ↔ Hits (3^(r+1)*w-1) := by
    have hi : 3*(6*t+1)+1=2*(2*(2*(2^r*(3*w)-1))) := by
      rw [pow_add, mul_assoc] at he
      rw [show 2^r*(3*w)=3*(2^r*w) by ring]
      rw [show 2^r*(2^2*w)=4*(2^r*w) by ring] at he
      omega
    refine (odds _ (by omega)).trans ?_
    rw [hi, pow_succ,mul_assoc]
    exact (twice _).trans ((twice _).trans ((twice _).trans (lift r (3*w) (by omega))))
  exact iff_congr a b

theorem adjacent (z : ℕ) (hz : z%4 = 3) : Hits (z-1) ↔ Hits (3*z-1) := by
  obtain ⟨u,he⟩ : ∃ u, z=4*u+3 := ⟨z/4,by omega⟩
  rw [show z-1=2*(2*u+1) by omega,show 3*z-1=2*(3*(2*u+1)+1) by omega]
  exact (twice _).trans ((odds _ (by omega)).trans (twice _).symm)

theorem splitOdd (x : ℕ) (hx : 0 < x) : ∃ r w, 0 < w ∧ Odd w ∧ x=2^r*w := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 1
    · exact ⟨0,x,hx,⟨x/2,by omega⟩,by simp⟩
    obtain ⟨r,w,hw,ho,h⟩ := ih (x/2) (by omega) (by omega)
    exact ⟨r+1,w,hw,ho,by rw [pow_succ',mul_assoc,← h]; omega⟩

theorem bridge (t : ℕ) (ht : 0 < t) (hc : t%16 = 10)
    (prev : ∀ s : ℕ, 0 < s → s < t → (Hits s ↔ Hits (6*s+1))) :
    Hits t ↔ Hits (6*t+1) := by
  have trip (x : ℕ) (hx : 0 < x) (h : x < 2*t) : Hits x ↔ Hits (3*x+1) := by
    by_cases ho : x%2 = 1
    · exact odds _ ho
    · obtain ⟨s,rfl⟩ : ∃ s, x=2*s := ⟨x/2,by omega⟩
      rw [show 3*(2*s)+1=6*s+1 by omega]
      exact (twice s).trans (prev s (by omega) (by omega))
  obtain ⟨j,hj⟩ : ∃ j, t = 8*j+2 := ⟨t/8,by omega⟩
  obtain ⟨r,w,hw,ho,he⟩ := splitOdd (6*j+2) (by omega)
  have hbig : 3*t+2=2^(r+2)*w := by
    rw [pow_add,show 2^r*2^2*w=4*(2^r*w) by ring,← he]
    omega
  have ht' : Hits t ↔ Hits (3^r*w-1) := by
    calc
      Hits t ↔ Hits (4*j+1) := by rw [show t=2*(4*j+1) by omega]; exact twice _
      _ ↔ Hits (3*(4*j+1)+1) := odds _ (by omega)
      _ ↔ Hits (3*j+1) := by
        rw [show 3*(4*j+1)+1=2*(2*(3*j+1)) by omega]
        exact (twice _).trans (twice _)
      _ ↔ Hits j := (trip j (by omega) (by omega)).symm
      _ ↔ Hits (2*j) := (twice _).symm
      _ ↔ Hits (3*(2*j)+1) := trip _ (by omega) (by omega)
      _ ↔ Hits (3^r*w-1) := by
        rw [show 3*(2*j)+1=2^r*w-1 by omega]
        exact lift r w hw
  have htop : Hits t ↔ Hits (3^(r+2)*w-1) := by
    rw [← lift (r+2) w hw,← hbig,show 3*t+2-1=3*t+1 by omega]
    exact trip _ ht (by omega)
  apply (reduce t r w ht hw hbig prev).mpr
  have hod : Odd (3^r*w) := (Odd.pow (by decide : Odd (3:ℕ))).mul ho
  obtain ⟨u,hu⟩ := hod
  rw [pow_succ' _ (r+1),pow_succ' _ r,mul_assoc,mul_assoc] at htop ⊢
  by_cases hz : 3^r*w % 4 = 3
  · exact htop.symm.trans (ht'.trans (adjacent _ hz))
  · exact (adjacent (3*(3^r*w)) (by omega)).symm

end PathC

theorem OMA.solution : OMA.R_oeis_a261690_c2_R1.H2 := by
  intro _
  dsimp only
  exact PathC.bridge
