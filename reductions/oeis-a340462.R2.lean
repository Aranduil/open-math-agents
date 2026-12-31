import OMAStatements.S_oeis_a340462

namespace OMA.R_oeis_a340462_R2

/-- The two discriminants of the even leg and the hypotenuse exclude a band
near the diagonal in the primitive Euclidean parametrization. -/
def H1 : Prop := ∀ s h w t : ℤ, 0 < h → h < s → IsCoprime s h →
  0 < t → s < w → 2*s < w+t →
  w^2+t^2 = 4*s^2+1 → w*t = 2*h^2 → 3*s^3 < 2*h^4

/-- For each odd Euclidean difference h, the possible sums s are determined
by divisor pairs of the two neighbors of 4 h². In the surviving band, the
odd leg s h must fail the triangular discriminant test. -/
def H2 : Prop := ∀ h s u v a b x : ℤ, 0 < h → h < s → Odd h → IsCoprime s h →
  3*s^3 < 2*h^4 → 0 < u → 0 < v → 0 < a → 0 < b →
  u*v = 4*h^2+1 → a*b = 4*h^2-1 → v-u = 4*s → a+b = 4*s →
  x^2 ≠ 8*s*h+1

theorem disc {n : ℕ} (hn : OMA.S_oeis_a340462.IsTriangular n) :
    ∃ k : ℤ, 0 ≤ k ∧ (2*k+1)^2 = 8*(n:ℤ)+1 := by
  obtain ⟨k, hk⟩ := hn
  have he := Nat.even_mul_succ_self k
  obtain ⟨j,hj⟩ := he
  have h : 2*n = k*(k+1) := by omega
  have hi : 2*(n:ℤ) = (k:ℤ)*(k+1) := by exact_mod_cast h
  exact ⟨k, by positivity, by nlinarith only [hi]⟩

private theorem oriented {A B C : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (py : PythagoreanTriple (A:ℤ) (B:ℤ) (C:ℤ)) (co : Nat.Coprime A B)
    (odd : (A:ℤ)%2 = 1) (ta : OMA.S_oeis_a340462.IsTriangular A)
    (tb : OMA.S_oeis_a340462.IsTriangular B) (tc : OMA.S_oeis_a340462.IsTriangular C)
    (band : H1) (pairs : H2) : False := by
  obtain ⟨m,n,hae,hbe,hce,hcop,hpar,hm⟩ := py.coprime_classification'
    (by simpa [Nat.Coprime] using co) odd (by exact_mod_cast hc)
  have hb' : 0 < (B:ℤ) := by exact_mod_cast hb
  have ha' : 0 < (A:ℤ) := by exact_mod_cast ha
  have hn : 0 < n := by
    by_contra! nn
    nlinarith only [hbe,hb',mul_nonpos_of_nonneg_of_nonpos hm nn]
  have hnm : n < m := by
    by_contra! h
    nlinarith only [hae,ha',sq_le_sq' (by omega : -n ≤ m) h]
  let s := m+n
  let h := m-n
  have hpos : 0 < h := by dsimp [h]; omega
  have hlt : h < s := by dsimp [h,s]; omega
  have hsodd : Odd s := by exact ⟨s/2, by dsimp [s]; omega⟩
  have hhodd : Odd h := by exact ⟨h/2, by dsimp [h]; omega⟩
  have csn : IsCoprime s n := by
    obtain ⟨i,j,ij⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    exact ⟨i,j-i,by dsimp [s]; linarith only [ij]⟩
  have cs2 : IsCoprime s 2 := by
    obtain ⟨i,hi⟩ := hsodd
    exact ⟨1,-i,by linarith only [hi]⟩
  obtain ⟨i,j,ij⟩ := cs2.mul_right csn
  have csh : IsCoprime s h := ⟨i+j,-j, by dsimp [s,h] at *; linarith only [ij]⟩
  obtain ⟨r,hr,er⟩ := disc ta
  obtain ⟨k,hk,ek⟩ := disc tb
  obtain ⟨l,hl,el⟩ := disc tc
  let z := 2*l+1
  let y := 2*k+1
  have ez : z^2 = 4*s^2+4*h^2+1 := by dsimp [z,s,h]; linarith only [el,hce]
  have ey : y^2 = 4*s^2-4*h^2+1 := by dsimp [y,s,h]; linarith only [ek,hbe]
  have ex : (2*r+1)^2 = 8*s*h+1 := by dsimp [s,h]; linarith only [er,hae]
  have sy : y < 2*s := by
    by_contra! e
    have hh := sq_le_sq' (by omega : -y ≤ 2*s) e
    nlinarith only [ey,hh, sq_le_sq' (by omega : -h ≤ 1) (by omega : 1 ≤ h)]
  have sz : 2*s < z := by
    by_contra! e
    have hh := sq_le_sq' (by dsimp [z]; omega : -(2*s) ≤ z) e
    nlinarith only [ez,hh,sq_nonneg h]
  let w := l+k+1
  let t := l-k
  have band' := band s h w t hpos hlt csh (by dsimp [t,y,z] at *; omega)
    (by dsimp [w,z] at *; omega) (by dsimp [w,t,z] at *; omega)
    (by dsimp [w,t,y,z] at *; linarith only [ey,ez])
    (by dsimp [w,t,y,z] at *; linarith only [ey,ez])
  apply pairs h s (z-2*s) (z+2*s) (2*s-y) (2*s+y) (2*r+1) hpos hlt hhodd csh band'
    (by omega) (by omega) (by omega) (by dsimp [y]; omega)
    (by linarith only [ez]) (by linarith only [ey]) (by ring) (by ring) ex

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340462.main := by
  rintro band pairs ⟨A,B,C,ha,hb,hc,py,co,ta,tb,tc⟩
  rcases py.even_odd_of_coprime (by simpa [Nat.Coprime] using co) with ho|ho
  · exact oriented hb ha hc py.symm co.symm ho.2 tb ta tc band pairs
  · exact oriented ha hb hc py co ho.1 ta tb tc band pairs

end OMA.R_oeis_a340462_R2
