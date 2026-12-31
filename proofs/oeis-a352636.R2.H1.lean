import OMAReductions.R_oeis_a352636_R2

/-!
H1 of @Gonhog-Creator's reduction. At yz = 4 the form factors as
(u-v)(u-3v). Taking u = 3v+1 or 3v+2 generates all odd numbers or
all positive multiples of four. Switching (y,z) from (2,2) to (4,1)
changes the offset from 48 to 258 and covers the other even class.
-/
namespace Split352636

private def Hit (n : ℕ) : Prop :=
  ∃ y z r u v : ℕ, n = r + y^4 + 2*z^4 ∧ u^2 + 3*v^2 = r + (y*z)*u*v

private theorem small (k : ℕ) (hk : k ≤ 52) : Hit (4*k+50) := by
  interval_cases k
  · exact ⟨0,1,48,0,4,by decide⟩
  · exact ⟨0,1,52,2,4,by decide⟩
  · exact ⟨1,0,57,3,4,by decide⟩
  · exact ⟨1,0,61,7,2,by decide⟩
  · exact ⟨0,1,64,4,4,by decide⟩
  · exact ⟨1,1,67,8,3,by decide⟩
  · exact ⟨1,0,73,5,4,by decide⟩
  · exact ⟨0,1,76,1,5,by decide⟩
  · exact ⟨1,0,81,9,0,by decide⟩
  · exact ⟨0,1,84,3,5,by decide⟩
  · exact ⟨1,2,57,9,4,by decide⟩
  · exact ⟨1,0,93,9,2,by decide⟩
  · exact ⟨1,0,97,7,4,by decide⟩
  · exact ⟨0,1,100,5,5,by decide⟩
  · exact ⟨3,0,25,5,0,by decide⟩
  · exact ⟨0,1,108,0,6,by decide⟩
  · exact ⟨0,1,112,2,6,by decide⟩
  · exact ⟨1,0,117,3,6,by decide⟩
  · exact ⟨1,0,121,11,0,by decide⟩
  · exact ⟨0,1,124,4,6,by decide⟩
  · exact ⟨1,0,129,9,4,by decide⟩
  · exact ⟨1,0,133,5,6,by decide⟩
  · exact ⟨1,1,135,9,6,by decide⟩
  · exact ⟨3,0,61,7,2,by decide⟩
  · exact ⟨0,1,144,6,6,by decide⟩
  · exact ⟨0,1,148,1,7,by decide⟩
  · exact ⟨1,2,121,13,6,by decide⟩
  · exact ⟨0,1,156,3,7,by decide⟩
  · exact ⟨0,3,0,0,0,by decide⟩
  · exact ⟨0,3,4,1,1,by decide⟩
  · exact ⟨1,0,169,11,4,by decide⟩
  · exact ⟨0,1,172,5,7,by decide⟩
  · exact ⟨0,3,16,2,2,by decide⟩
  · exact ⟨1,0,181,13,2,by decide⟩
  · exact ⟨1,2,153,15,6,by decide⟩
  · exact ⟨0,3,28,1,3,by decide⟩
  · exact ⟨0,1,192,0,8,by decide⟩
  · exact ⟨0,1,196,2,8,by decide⟩
  · exact ⟨1,0,201,3,8,by decide⟩
  · exact ⟨1,3,43,8,1,by decide⟩
  · exact ⟨0,1,208,4,8,by decide⟩
  · exact ⟨0,3,52,2,4,by decide⟩
  · exact ⟨1,0,217,5,8,by decide⟩
  · exact ⟨2,1,204,16,2,by decide⟩
  · exact ⟨0,3,64,4,4,by decide⟩
  · exact ⟨0,1,228,6,8,by decide⟩
  · exact ⟨1,2,201,17,4,by decide⟩
  · exact ⟨0,3,76,1,5,by decide⟩
  · exact ⟨1,0,241,7,8,by decide⟩
  · exact ⟨0,1,244,1,9,by decide⟩
  · exact ⟨3,0,169,11,4,by decide⟩
  · exact ⟨0,1,252,3,9,by decide⟩
  · exact ⟨0,1,256,8,8,by decide⟩

theorem all (n : ℕ) (hn : 46 < n) : Hit n := by
  by_cases odd : n % 2 = 1
  · by_cases h : n = 47
    · subst n
      exact ⟨1,1,44,2,4,by decide⟩
    let k := (n-49)/2
    exact ⟨2,2,2*k+1,3*k+1,k,by dsimp [k]; omega,by ring⟩
  by_cases four : n % 4 = 0
  · let k := (n-48)/4
    by_cases h : k = 0
    · exact ⟨2,2,0,0,0,by dsimp [k] at h; omega,by decide⟩
    let j := k-1
    exact ⟨2,2,4*j+4,3*j+2,j,by dsimp [j,k]; dsimp [k] at h; omega,by ring⟩
  by_cases h : n ≤ 258
  · rw [show n = 4*((n-50)/4)+50 by omega]
    exact small _ (by omega)
  let k := (n-262)/4
  exact ⟨4,1,4*k+4,3*k+2,k,by dsimp [k]; omega,by ring⟩

end Split352636

theorem OMA.solution : OMA.R_oeis_a352636_R2.H1 := Split352636.all

