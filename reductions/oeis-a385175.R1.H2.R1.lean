import OMAReductions.R_oeis_a385175_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A385175
-- The digit membership lemma is from @thatoneguy006, PR 129366.

/-!
# A separation principle for cubes with restricted digits

If q*x is close to a multiple of 10^(t+s), the cube has an s-digit
block taken from a reduced fraction j/q^3. A finite test of these
fractions rules out entire neighborhoods at every decimal scale.
-/

namespace OMA.R_oeis_a385175_R1_H2_R1

private lemma digit_mem (d i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = d → d ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 10 ^ (i + 1) * 10 = 10 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

private theorem floor_block {g r C B : ℕ} {j e : ℤ} (hg : 0 < g)
    (hB : 0 < B) (hj : 0 ≤ j) (err : e.natAbs < B)
    (eq : (g:ℤ)*r = j*C*B + e) (nd : ¬ g ∣ j.toNat*C) :
    r / B = j.toNat*C/g := by
  let d := j.toNat*C/g
  have hmod : 0 < j.toNat*C%g :=
    Nat.pos_of_ne_zero (fun h => nd (Nat.dvd_of_mod_eq_zero h))
  have hr := Nat.mod_lt (j.toNat*C) hg
  have hx := Nat.div_add_mod (j.toNat*C) g
  change g*d + _ = _ at hx
  have low : g*d+1 ≤ j.toNat*C := by omega
  have high : j.toNat*C+1 ≤ g*(d+1) := by rw [Nat.mul_add]; omega
  have l : (g:ℤ)*d + 1 ≤ j*C := by
    simpa only [Int.toNat_of_nonneg hj] using
      (show (g:ℤ)*d + 1 ≤ (j.toNat:ℤ)*C by exact_mod_cast low)
  have u : j*C+1 ≤ (g:ℤ)*(d+1) := by
    simpa only [Int.toNat_of_nonneg hj] using
      (show (j.toNat:ℤ)*C+1 ≤ (g:ℤ)*(d+1) by exact_mod_cast high)
  have hb : (0:ℤ)<B := by exact_mod_cast hB
  have gp : (0:ℤ)<g := by exact_mod_cast hg
  have a : (d:ℤ)*B ≤ r := by
    apply (Int.mul_le_mul_left gp).mp
    linarith [mul_le_mul_of_nonneg_right l hb.le, show -(B:ℤ)<e by omega]
  have z : (r:ℤ)<(d+1)*(B:ℤ) := by
    apply (Int.mul_lt_mul_left gp).mp
    linarith [mul_le_mul_of_nonneg_right u hb.le, show e<(B:ℤ) by omega]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB).mpr
    (by exact_mod_cast z))) ((Nat.le_div_iff_mul_le hB).mpr (by exact_mod_cast a))

private theorem approximate (x q s t : ℕ) (a b : ℤ)
    (hq : 1<q) (hu : (10:ℕ).Coprime q) (hb : IsCoprime b (q:ℤ))
    (eq : (q:ℤ)*x = a*(10^s*10^t)+b) (tiny : b.natAbs^3<10^t) :
    ∃ j : ℕ, j<q^3 ∧ j.Coprime q ∧ (x^3 / 10^t)%10^s = j*10^s/q^3 := by
  let C := 10^s
  let B := 10^t
  let r := x^3 % (C*B)
  let w := x^3 / (C*B)
  let j : ℤ := a^3*(C*B)^2+3*a^2*(C*B)*b+3*a*b^2-q^3*w
  have hB : 0<B := by unfold B; positivity
  have hC : 0<C := by unfold C; positivity
  have hg : 0<q^3 := by positivity
  have he : (b^3).natAbs<B := by rwa [Int.natAbs_pow]
  have hx : (r:ℤ)+(C:ℤ)*B*w=(x:ℤ)^3 := by
    exact_mod_cast (show r+C*B*w=x^3 from Nat.mod_add_div _ _)
  have h : ((q^3:ℕ):ℤ)*r = j*C*B+b^3 := by
    have hq' : (q:ℤ)*x = a*(C*B)+b := by simpa [C,B] using eq
    rw [Int.natCast_pow]
    dsimp only [j]
    linear_combination congrArg (fun z : ℤ => z^3) hq' + (q:ℤ)^3 * hx
  have co : IsCoprime j (q:ℤ) := by
    have c := (hb.pow_left (m:=3)).neg_left.add_mul_left_left ((q:ℤ)^2*r)
    have heq : -(b^3) + (q:ℤ)*(q^2*r) = j*C*B := by
      rw [Int.natCast_pow] at h
      linarith
    rw [heq] at c
    exact c.of_mul_left_left.of_mul_left_left
  have jl : 0≤j := by
    by_contra! hj
    have neg : j*(C:ℤ) ≤ -1 := by
      have cpos : 1 ≤ (C:ℤ) := by omega
      nlinarith
    have h1 := mul_le_mul_of_nonneg_right neg (show 0≤(B:ℤ) by omega)
    have h2 : (0:ℤ)≤((q^3:ℕ):ℤ)*r := by positivity
    omega
  have cp : j.toNat.Coprime q := by
    rw [Int.isCoprime_iff_nat_coprime] at co
    simpa [show j.natAbs=j.toNat by omega] using co
  have nd : ¬ q^3 ∣ j.toNat*C := by
    intro hd
    have d := dvd_trans (dvd_pow_self q (by decide : 3≠0)) hd
    exact (show q≠1 by omega) ((cp.mul_left (hu.pow_left s)).symm.eq_one_of_dvd d)
  have f := floor_block hg hB jl he h nd
  have bound : j.toNat<q^3 := by
    have rlt : r<C*B := Nat.mod_lt _ (by positivity)
    have l := (Nat.div_lt_iff_lt_mul hB).mpr rlt
    rw [f,Nat.div_lt_iff_lt_mul hg] at l
    rw [mul_comm C] at l
    exact (Nat.mul_lt_mul_right hC).mp l
  exact ⟨_,bound,cp,(Nat.mod_mul_left_div_self _ B C).symm.trans f⟩

theorem separation (x q s t : ℕ) (a b : ℤ) (hq : 1<q) (hu : (10:ℕ).Coprime q)
    (hb : IsCoprime b (q:ℤ)) (eq : (q:ℤ)*x = a*(10^s*10^t)+b)
    (len : 10^s*10^t≤x^3) (nz : 0 ∉ Nat.digits 10 (x^3))
    (small : (Nat.digits 10 (x^3)).toFinset.card ≤ 3)
    (forbid : ∀ j : Fin (q^3), j.val.Coprime q →
      let A := (Finset.range s).image (fun i => ((j.val*10^s/q^3)/10^i)%10)
      0 ∈ A ∨ 3<A.card) : 10^t ≤ b.natAbs^3 := by
  by_contra! tiny
  obtain ⟨j,hj,cp,d⟩ := approximate x q s t a b hq hu hb eq tiny
  have sub : (Finset.range s).image (fun i => ((j*10^s/q^3)/10^i)%10) ⊆
      (Nat.digits 10 (x^3)).toFinset := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have il := Finset.mem_range.mp hi
    apply List.mem_toFinset.mpr
    apply digit_mem _ (t+i)
    · rw [show t+i+1=t+(i+1) by omega,pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) il)).trans
        ((mul_comm _ _).le.trans len)
    · have dv : 10*10^i ∣ 10^s := by
        rw [mul_comm, ← pow_succ]
        exact pow_dvd_pow 10 il
      rw [← d,pow_add,← Nat.div_div_eq_div_mul,← Nat.mod_mul_left_div_self,
        ← Nat.mod_mul_left_div_self ((x^3/10^t)%10^s),Nat.mod_mod_of_dvd _ dv]
  rcases forbid ⟨j,hj⟩ cp with bad|bad
  · exact nz (List.mem_toFinset.mp (sub bad))
  · exact bad.not_ge ((Finset.card_le_card sub).trans small)

private theorem nofive (x : ℕ) (h : 5 ∣ x) :
    let A := (Finset.univ : Finset (Fin 6)).image
      (fun i => ((x % 1000000)^3 % 1000000) / 10^i.val % 10)
    0 ∈ A ∨ 3 ≤ A.card := by
  intro A
  let z := (x % 1000000)^3 % 1000000
  have hz : 125 ∣ z%1000 := by
    have h1 : 5 ∣ x%1000000 := by omega
    have h2 : 125 ∣ (x%1000000)^3 := pow_dvd_pow_of_dvd h1 3
    unfold z
    omega
  have test : ∀ j : Fin 1000, 125 ∣ j.val →
      let D := (Finset.range 3).image (fun i => j.val/10^i%10)
      0 ∈ D ∨ 3 ≤ D.card := by decide +kernel
  have sub : (Finset.range 3).image (fun i => (z%1000)/10^i%10) ⊆ A := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    have il := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,?_⟩
    change z/10^i%10 = z%1000/10^i%10
    have dv : 10*10^i ∣ 1000 := by interval_cases i <;> decide
    rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_div_self (z%1000),
      Nat.mod_mod_of_dvd _ dv]
  rcases test ⟨_,Nat.mod_lt _ (by decide)⟩ hz with e|e
  · exact .inl (sub e)
  · exact .inr (e.trans (Finset.card_le_card sub))

set_option maxRecDepth 18000 in
private theorem probe7 :
    ∀ j : Fin (7^3), j.val.Coprime 7 →
    let A := (Finset.range 7).image (fun i => ((j.val*10^7/7^3)/10^i)%10)
    0 ∈ A ∨ 3<A.card := by decide +kernel

set_option maxRecDepth 18000 in
private theorem probe9 :
    ∀ j : Fin (9^3), j.val.Coprime 9 →
    let A := (Finset.range 7).image (fun i => ((j.val*10^7/9^3)/10^i)%10)
    0 ∈ A ∨ 3<A.card := by decide +kernel

set_option maxRecDepth 18000 in
private theorem probe11 :
    ∀ j : Fin (11^3), j.val.Coprime 11 →
    let A := (Finset.range 8).image (fun i => ((j.val*10^8/11^3)/10^i)%10)
    0 ∈ A ∨ 3<A.card := by decide +kernel

set_option maxRecDepth 18000 in
private theorem probe13 :
    ∀ j : Fin (13^3), j.val.Coprime 13 →
    let A := (Finset.range 11).image (fun i => ((j.val*10^11/13^3)/10^i)%10)
    0 ∈ A ∨ 3<A.card := by decide +kernel

/-- The odd roots with no factor 5, separated at all scales. -/
def H1 : Prop :=
  ∀ x : ℕ, x%2=1 → ¬ 5 ∣ x →
    ((Finset.univ : Finset (Fin 6)).image
      (fun i => ((x%1000000)^3%1000000)/10^i.val%10)).card ≤ 2 →
    0 ∉ Nat.digits 10 (x^3) → (Nat.digits 10 (x^3)).toFinset.card ≤ 3 →
    (∀ q s t : ℕ, (q,s) ∈ ([(7,7), (9,7), (11,8), (13,11)] : List (ℕ × ℕ)) →
      10^s*10^t ≤ x^3 → ∀ a b : ℤ, IsCoprime b (q:ℤ) →
        (q:ℤ)*x = a*(10^s*10^t)+b → 10^t ≤ b.natAbs^3) →
    x^3 ≤ 3163316636166336

/-- The even roots with no factor 5, separated at all scales. -/
def H2 : Prop :=
  ∀ x : ℕ, x%2=0 → ¬ 5 ∣ x →
    ((Finset.univ : Finset (Fin 6)).image
      (fun i => ((x%1000000)^3%1000000)/10^i.val%10)).card ≤ 2 →
    0 ∉ Nat.digits 10 (x^3) → (Nat.digits 10 (x^3)).toFinset.card ≤ 3 →
    (∀ q s t : ℕ, (q,s) ∈ ([(7,7), (9,7), (11,8), (13,11)] : List (ℕ × ℕ)) →
      10^s*10^t ≤ x^3 → ∀ a b : ℤ, IsCoprime b (q:ℤ) →
        (q:ℤ)*x = a*(10^s*10^t)+b → 10^t ≤ b.natAbs^3) →
    x^3 ≤ 3163316636166336

theorem main : H1 → H2 → OMA.R_oeis_a385175_R1.H2 := by
  intro h1 h2 x A hz ha B hd hb hc hsub
  have nf : ¬ 5 ∣ x := by
    intro h
    rcases nofive x h with e|e
    · exact hz e
    · exact (by decide : ¬ 3 ≤ 2) (e.trans ha)
  have nz : 0 ∉ Nat.digits 10 (x^3) := by
    intro h
    exact (Finset.mem_union.mp (hsub (List.mem_toFinset.mpr h))).elim hz hb
  have small : (Nat.digits 10 (x^3)).toFinset.card ≤ 3 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hc)
  suffices sep : ∀ q s t : ℕ,
      (q,s) ∈ ([(7,7), (9,7), (11,8), (13,11)] : List (ℕ × ℕ)) →
      10^s*10^t ≤ x^3 → ∀ a b : ℤ, IsCoprime b (q:ℤ) →
        (q:ℤ)*x = a*(10^s*10^t)+b → 10^t ≤ b.natAbs^3 by
    by_cases e : x%2=1
    · exact h1 x e nf ha nz small sep
    · exact h2 x (by omega) nf ha nz small sep
  intro q s t hp hl a b co eq
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact separation x 7 7 t a b (by decide) (by decide) co eq hl nz small probe7
  · exact separation x 9 7 t a b (by decide) (by decide) co eq hl nz small probe9
  · exact separation x 11 8 t a b (by decide) (by decide) co eq hl nz small probe11
  · exact separation x 13 11 t a b (by decide) (by decide) co eq hl nz small probe13

end OMA.R_oeis_a385175_R1_H2_R1
