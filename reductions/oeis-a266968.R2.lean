import OMAStatements.S_oeis_a266968

/-
# A266968: multiplicity, weighted dilation and cubic collisions

Credit: @retiredrats
Source: https://oeis.org/A266968
For the ncard bookkeeping, following @perturbedmuffin:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a266968.R1.lean#L28-L58 (via LTS Wiki)

The completed equation for 8n+1 has weights (12,15,20,30).
Multiplication by an odd sixtieth power preserves multiplicity.
Two representations with a common (x,y) are detected by factoring
a difference of triangular numbers. After removing these cases,
it suffices to find an admissible (x,y) avoiding one prescribed pair.
-/
namespace OMA.R_oeis_a266968_R2
open OMA.S_oeis_a266968

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n < 8388608 →
    (∃ x y z w : ℕ, P n x y z w) ∧
    (n ∉ ([2,6,7,14,21,22,26,41,51,184,189,206,225,229,526,708] : List ℕ) →
      ∃ u v : ℕ × ℕ × ℕ × ℕ, u ≠ v ∧ P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
        P n v.1 v.2.1 v.2.2.1 v.2.2.2)

def H2 : Prop :=
  ∀ n : ℕ, 8388608 ≤ n →
    (∀ t m : ℕ, Odd t → 1 < t → 708 < m → 8*n+1 ≠ t^60*(8*m+1)) →
    (∀ x y a b w d : ℕ, 0 < a → a < b → 0 < w → 0 < d →
      2*b^3 = 2*a^3+d*(2*w+d+1) → x^5+y^4+b^3+w*(w+1)/2 ≠ n) →
    ∀ x₀ y₀ : ℕ, ∃ x y z w : ℕ, (x ≠ x₀ ∨ y ≠ y₀) ∧ P n x y z w

theorem finite_fibre (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨hz,hw,e⟩
  dsimp only at hz hw e
  have h1 := Nat.le_self_pow (by decide : 5 ≠ 0) x
  have h2 := Nat.le_self_pow (by decide : 4 ≠ 0) y
  have h3 := Nat.le_self_pow (by decide : 3 ≠ 0) z
  have h4 : w ≤ w*(w+1)/2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left _ (by omega))
  exact ⟨by change x ≤ n;omega,by change y ≤ n;omega,
    by change z ≤ n;omega,by change w ≤ n;omega⟩

theorem double {n : ℕ} {u v : ℕ × ℕ × ℕ × ℕ} (ne : u ≠ v)
    (p : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (q : P n v.1 v.2.1 v.2.2.1 v.2.2.2) : 1 < a n :=
  (Set.one_lt_ncard (finite_fibre n)).mpr ⟨u,p,v,q,ne⟩

theorem twice (w : ℕ) : 2*(w*(w+1)/2) = w*(w+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd w with e|e
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp e) _
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp e.add_one) _

theorem square_form (n x y z w : ℕ) :
    x^5+y^4+z^3+w*(w+1)/2 = n ↔
      8*x^5+8*y^4+8*z^3+(2*w+1)^2 = 8*n+1 := by
  have h := twice w
  constructor <;> intro e <;> nlinarith only [h,e]

theorem scale {t m n : ℕ} (odd : Odd t) (up : 1 < t)
    (eq : 8*n+1 = t^60*(8*m+1)) (two : 1 < a m) : 1 < a n := by
  obtain ⟨j,hj⟩ := odd.pow (n:=30)
  let f : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun u =>
    (t^12*u.1,t^15*u.2.1,t^20*u.2.2.1,t^30*u.2.2.2+j)
  have inj : Function.Injective f := by
    rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ e
    simp only [f,Prod.mk.injEq] at e
    obtain ⟨ex,ey,ez,ew⟩ := e
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by positivity) ex)
      (Prod.ext (Nat.eq_of_mul_eq_mul_left (by positivity) ey)
        (Prod.ext (Nat.eq_of_mul_eq_mul_left (by positivity) ez)
          (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel ew))))
  have maps (u : ℕ × ℕ × ℕ × ℕ) (p : P m u.1 u.2.1 u.2.2.1 u.2.2.2) :
      P n (f u).1 (f u).2.1 (f u).2.2.1 (f u).2.2.2 := by
    rcases u with ⟨x,y,z,w⟩
    change P m x y z w at p
    obtain ⟨hz,hw,e⟩ := p
    change P n (t^12*x) (t^15*y) (t^20*z) (t^30*w+j)
    refine ⟨by positivity,by positivity,(square_form _ _ _ _ _).mpr ?_⟩
    have a : 2*(t^30*w+j)+1 = t^30*(2*w+1) := by rw [hj];ring
    rw [a,eq,← (square_form _ _ _ _ _).mp e]
    ring
  obtain ⟨u,h,v,g,ne⟩ := (Set.one_lt_ncard (finite_fibre m)).mp two
  exact double (u:=f u) (v:=f v) (fun e => ne (inj e)) (maps u h) (maps v g)

theorem collision {n x y a' b w d : ℕ} (pos : 0 < a') (lt : a' < b)
    (hw : 0 < w) (hd : 0 < d)
    (gap : 2*b^3 = 2*a'^3+d*(2*w+d+1)) (e : x^5+y^4+b^3+w*(w+1)/2 = n) :
    1 < a n := by
  apply double (u:=(x,y,b,w)) (v:=(x,y,a',w+d))
  · simp only [ne_eq,Prod.mk.injEq];omega
  · exact ⟨pos.trans lt,hw,e⟩
  · change P n x y a' (w+d)
    refine ⟨pos,by omega,?_⟩
    nlinarith only [twice w,twice (w+d),gap,e]

/-- For example, any x,y and any positive a'<b produce a double
representation by taking d=1 and w=b^3-a'^3-1. -/
theorem neighbours (x y a' b : ℕ) (pos : 0 < a') (lt : a' < b) :
    1 < a (x^5+y^4+b^3+(b^3-a'^3-1)*(b^3-a'^3-1+1)/2) := by
  have u := Nat.pow_le_pow_left (show a'+1 ≤ b by omega) 3
  have g : a'^3+2 ≤ b^3 := by nlinarith
  exact collision (d:=1) pos lt (by omega) (by decide) (by omega) rfl

theorem many (small : H1) (large : H2) (n : ℕ) (hn : 708 < n) : 1 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lo : n < 8388608
    · obtain ⟨u,v,ne,p,q⟩ := (small n (by omega) lo).2 (by intro g; simp at g;omega)
      exact double ne p q
    by_contra bad
    have uniqueScale : ∀ t m : ℕ, Odd t → 1 < t → 708 < m → 8*n+1 ≠ t^60*(8*m+1) := by
      intro t m odd up hi eq
      have p : 1 < t^60 := Nat.one_lt_pow (by decide) up
      have w := Nat.mul_lt_mul_of_pos_right p (by omega : 0 < 8*m+1)
      exact bad (scale odd up eq (ih m (by omega) hi))
    have free := large n (by omega) uniqueScale fun x y u v w d hu h hw hd g e =>
      bad (collision (x:=x) (y:=y) hu h hw hd g e)
    obtain ⟨x,y,z,w,_,p⟩ := free 0 0
    obtain ⟨X,Y,Z,W,d,q⟩ := free x y
    exact bad (double (u:=(x,y,z,w)) (v:=(X,Y,Z,W))
      (by simp only [ne_eq,Prod.mk.injEq];omega) p q)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266968.main := by
  intro small large n
  by_cases upper : 708 < n
  · have h := many small large n upper
    exact ⟨fun _ => by omega,fun e => by omega⟩
  by_cases lo : 1 < n
  · obtain ⟨⟨x,y,z,w,p⟩,extra⟩ := small n lo (by omega)
    refine ⟨fun _ => (Set.ncard_pos (finite_fibre n)).mpr ⟨(x,y,z,w),p⟩,?_⟩
    intro eq
    by_contra bad
    obtain ⟨u,v,d,h1,h2⟩ := extra (by simpa using bad)
    have := double d h1 h2
    omega
  refine ⟨fun e => (lo e).elim,?_⟩
  intro eq
  obtain ⟨⟨x,y,z,w⟩,hz,hw,e⟩ := (Set.ncard_pos (finite_fibre n)).mp
    (show 0 < a n by omega)
  dsimp only at hz hw e
  have ht : w ≤ w*(w+1)/2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left _ (by omega))
  have : 0 < z^3 := pow_pos hz _
  omega

end OMA.R_oeis_a266968_R2
