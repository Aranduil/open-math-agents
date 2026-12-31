import OMAReductions.R_oeis_a373610_R1_H2_R1

namespace OMA.R_oeis_a373610_R1_H2_R1_H1_R1

open OMA.S_oeis_a373610

/-- The four remaining residue classes modulo 7, with both permitted
classes modulo 5 retained. -/
def H1 : Prop := ∀ n ∈ S, n%5=0 ∨ n%5=1 → n%7=2 → n ≤ 4005819

def H2 : Prop := ∀ n ∈ S, n%5=0 ∨ n%5=1 → n%7=3 → n ≤ 4005819

def H3 : Prop := ∀ n ∈ S, n%5=0 ∨ n%5=1 → n%7=4 → n ≤ 4005819

def H4 : Prop := ∀ n ∈ S, n%5=0 ∨ n%5=1 → n%7=6 → n ≤ 4005819

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a373610_R1_H2_R1.H1 := by
  intro two three four six n hn h5 h70 h71 h75
  have tab : ∀ i : Fin 7, i.val≠0 → i.val≠1 → i.val≠5 →
      i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=6 := by decide
  have classes := tab ⟨n%7, Nat.mod_lt _ (by decide)⟩ h70 h71 h75
  rcases classes with h | h | h | h
  · exact two n hn h5 h
  · exact three n hn h5 h
  · exact four n hn h5 h
  · exact six n hn h5 h

end OMA.R_oeis_a373610_R1_H2_R1_H1_R1
