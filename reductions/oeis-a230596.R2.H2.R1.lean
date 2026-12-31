import OMAReductions.R_oeis_a230596_R2

/-
# A230596: integral reflections for seven fixed prime parameters

Credit: @retiredrats
Source: https://oeis.org/A230596
Norm motivation and the cases x=1,3,6: see @PythonProgrammer77's note.
-- Source: https://lefttosolve.com/p/oeis-a230596 (via LTS Wiki)

Write m=h(h+1)=2x. If F=1+mD² is composite, take its least prime
factor p. Pigeonhole in a rectangle of side lengths just above
sqrt(hp), sqrt(p/h) gives a nonzero (a,b) such that
  a + mDb = 0 mod p,  N = a²+mb² = pk,  1 ≤ k < 2h+1.
The local table both excludes p < 2h+1 and proves integrality of
the reflection of (1,D) in the line through (a,b). This gives a
second norm representation with strictly smaller absolute second
coordinate, and hence a positive triangular-product witness.
The restriction that x be the least summand is handled separately.
-/

namespace OMA.R_oeis_a230596_R2_H2_R1

def H1 : Prop :=
  ∀ h : ℕ, h ∈ ([1,2,3,5,6,14,21] : List ℕ) →
    ∀ k : ℕ, 0 < k → k < 2*h+1 → ∀ a b : ℤ,
      (k:ℤ) ∣ a^2+(h:ℤ)*(h+1)*b^2 →
        (k:ℤ) ∣ 2*a^2 ∧ (k:ℤ) ∣ 2*a*b

def H2 : Prop := ∀ n : ℕ, 100 ≤ n →
    let B := fun m : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n<a^2 ∧ n<b^2 ∧ m=a*b
    ((B (8*n-15) ∧ ((8*n+17).Prime ∨ B (8*n+17))) ∨
      ((8*n-15).Prime ∧ B (8*n+17))) →
    (∀ h ∈ ([1,2,3,5,6,14,21] : List ℕ), ∀ x : ℕ, 2*x=h*(h+1) → x<n →
       (1+2*x*(n-x)^2).Prime ∨
         ∃ y : ℕ, 0 < y ∧ y < x ∧ 2*y ≤ n-x ∧ IsSquare (8*x*y*(n-x-y)+1)) →
    ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧ x*y*z=t*(t+1)/2 ∧
      p.Prime ∧ p ≠ 2 ∧ 8*x+1=p^2


theorem lattice (h p D : ℕ) (hp : p.Prime) (pos : 0 < h) (big : h < p) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a^2 < (h:ℤ)*p ∧ (h:ℤ)*b^2 ≤ p ∧
      (p:ℤ) ∣ a+(h:ℤ)*(h+1)*D*b := by
  let r := (h*p).sqrt
  let s := (p/h).sqrt
  have rb : r^2 < h*p := by
    have l : r^2 ≤ h*p := by rw [pow_two];exact Nat.sqrt_le _
    by_contra! bad
    have eq : r^2=h*p := by omega
    have pp : p ∣ r := hp.dvd_of_dvd_pow (eq.symm ▸ dvd_mul_left _ _ : p ∣ r^2)
    have gt : 0 < r := Nat.sqrt_pos.mpr (Nat.mul_pos pos hp.pos)
    have := Nat.le_of_dvd gt pp
    nlinarith only [eq,Nat.pow_le_pow_left this 2,Nat.mul_lt_mul_of_pos_right big hp.pos]
  have sb : h*s^2 ≤ p := by rw [pow_two];exact (Nat.mul_le_mul_left h (Nat.sqrt_le (p/h))).trans (Nat.mul_div_le _ _)
  have card : p < (r+1)*(s+1) := by
    have c : h*p < (r+1)*(r+1) := Nat.lt_succ_sqrt _
    have d : p < (s+1)*(s+1)*h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_sqrt _)
    have t := Nat.mul_lt_mul_of_lt_of_lt c d
    have tmp : p*p < (r+1)*(s+1)*((r+1)*(s+1)) := by
      apply (Nat.mul_lt_mul_left pos).mp
      nlinarith only [t]
    by_contra! u
    exact (not_le_of_gt tmp) (Nat.mul_le_mul u u)
  let m : ℤ := h*(h+1:ℤ)*D
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f : (Fin (r+1) × Fin (s+1)) → ZMod p := fun u => (u.1.val:ZMod p) + m*u.2.val
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using card)
  let a : ℤ := i.val-k.val
  let b : ℤ := j.val-l.val
  have aa : a.natAbs ≤ r := by unfold a;omega
  have bb : b.natAbs ≤ s := by unfold b;omega
  have ar : a.natAbs^2<h*p := lt_of_le_of_lt (Nat.pow_le_pow_left aa 2) rb
  have br : h*b.natAbs^2≤p := le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bb 2)) sb
  refine ⟨a,b,?_,?_,?_,?_⟩
  · by_contra! bad
    apply ne
    unfold a b at bad
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rw [← Int.natAbs_sq];exact_mod_cast ar
  · rw [← Int.natAbs_sq];exact_mod_cast br
  · change (p:ℤ) ∣ a+m*b
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change (i.val:ZMod p)+(m:ZMod p)*j.val=(k.val:ZMod p)+(m:ZMod p)*l.val at eq
    unfold a b
    push_cast
    linear_combination eq

theorem reflected {m D a b N : ℤ} (mp : 1 < m) (an : a ≠ 0)
    (bn : b ≠ 0) (nn : N = a^2+m*b^2) (small : N < 1+m*D^2)
    (diva : N ∣ 2*a*(a+m*D*b)) (divb : N ∣ 2*b*(a+m*D*b)) :
    ∃ u v : ℤ, u^2+m*v^2=1+m*D^2 ∧ v^2 < D^2 := by
  obtain ⟨A,e⟩ := diva
  obtain ⟨B,f⟩ := divb
  have pos : 0 < N := by rw [nn];positivity
  have dot : 2*(a+m*D*b)=a*A+m*b*B := by
    apply mul_left_cancel₀ pos.ne'
    rw [nn] at e f ⊢
    linear_combination a*e + m*b*f
  have ortho : A^2+m*B^2=2*A+2*m*D*B := by
    apply mul_left_cancel₀ pos.ne'
    rw [nn] at e f ⊢
    linear_combination (2-A)*e+(2*m*D-m*B)*f-2*(a+m*D*b)*dot
  have ratios : a*B=b*A := by
    apply mul_left_cancel₀ pos.ne'
    linear_combination b*e-a*f
  have notzero : A ≠ 0 := by
    intro z
    rw [z,mul_zero] at e
    have ab := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by decide) an)
    have t : a= -(m*D*b) := by omega
    have sb : 1 ≤ b^2 := by
      rcases lt_or_gt_of_ne bn with h|h <;> nlinarith
    have lower : 1 ≤ m*b^2 := by nlinarith
    have eq : N = (m*b^2)*(1+m*D^2) := by rw [nn,t];ring
    nlinarith only [small,eq,mul_le_mul_of_nonneg_right lower (show 0 ≤ 1+m*D^2 by positivity)]
  have notzero' : B ≠ 0 := by
    intro z
    rw [z,mul_zero] at ratios
    exact mul_ne_zero bn notzero ratios.symm
  refine ⟨A-1,B-D,by nlinarith only [ortho],?_⟩
  by_contra! ge
  have le : A^2 ≤ 2*A := by nlinarith only [ortho,mul_le_mul_of_nonneg_left ge (show 0 ≤ m by omega)]
  have cases : A=1 ∨ A=2 := by
    have l : 0 ≤ A := by nlinarith [sq_nonneg A]
    have h : A ≤ 2 := by nlinarith
    omega
  rcases cases with e1|e2
  · rw [e1] at ortho
    have dv : m ∣ 1 := ⟨B^2-2*D*B,by nlinarith only [ortho]⟩
    have smallm := Int.le_of_dvd (by decide : (0:ℤ) < 1) dv
    omega
  · rw [e2] at ortho ratios
    have z : m*B*(B-2*D)=0 := by nlinarith
    have Bval := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by omega : m ≠ 0) notzero')
    have ba : b=a*D := by nlinarith [congrArg (a * ·) Bval]
    have sa : 1 ≤ a^2 := by rcases lt_or_gt_of_ne an with h|h <;> nlinarith
    have eq : N=a^2*(1+m*D^2) := by rw [nn,ba];ring
    nlinarith only [small,eq,mul_le_mul_of_nonneg_right sa (show 0 ≤ 1+m*D^2 by positivity)]

theorem congruence_condition {h p D : ℕ} (hp : p.Prime)
    (div : p ∣ 1+h*(h+1)*D^2)
    (tab : ∀ k : ℕ, 0 < k → k < 2*h+1 → ∀ a b : ℤ,
      (k:ℤ) ∣ a^2+(h:ℤ)*(h+1)*b^2 → (k:ℤ) ∣ 2*a^2 ∧ (k:ℤ) ∣ 2*a*b) :
    2*h+1 ≤ p := by
  by_contra! bad
  have dv : (p:ℤ) ∣ (1:ℤ)^2+(h:ℤ)*(h+1)*(D:ℤ)^2 := by
    rw [one_pow];exact_mod_cast div
  have d := (tab p hp.pos bad 1 D dv).1
  norm_num at d
  have d : p ∣ 2 := by exact_mod_cast d
  have e : p=2 := (Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one
  rw [e] at div
  have m := dvd_mul_of_dvd_left (Nat.two_dvd_mul_add_one h) (D^2)
  have := (Nat.dvd_add_left m).mp div
  omega

theorem normD {h D : ℕ} (hpos : 0 < h) (dpos : 0 < D)
    (composite : ¬ (1+h*(h+1)*D^2).Prime)
    (tab : ∀ k : ℕ, 0 < k → k < 2*h+1 → ∀ a b : ℤ,
      (k:ℤ) ∣ a^2+(h:ℤ)*(h+1)*b^2 → (k:ℤ) ∣ 2*a^2 ∧ (k:ℤ) ∣ 2*a*b) :
    ∃ u v : ℕ, u^2+h*(h+1)*v^2=1+h*(h+1)*D^2 ∧ v < D := by
  let m := h*(h+1)
  have mp : 1 < m := by unfold m;nlinarith
  let F := 1+m*D^2
  have one : 1 < F := by unfold F m;exact Nat.lt_add_of_pos_right (by positivity)
  let p := F.minFac
  have hp : p.Prime := Nat.minFac_prime one.ne'
  have dv : p ∣ F := Nat.minFac_dvd F
  have ub : p^2 ≤ F := Nat.minFac_sq_le_self (by omega) composite
  have big := congruence_condition hp (D:=D) dv tab
  obtain ⟨a,b,nz,ar,bs,pa⟩ := lattice h p D hp hpos (by omega)
  have dd : (p:ℤ) ∣ 1+(m:ℤ)*D^2 := by exact_mod_cast dv
  change (p:ℤ) ∣ a+(m:ℤ)*D*b at pa
  let N := a^2+(m:ℤ)*b^2
  have norm : (p:ℤ) ∣ N := by
    have id : N = (a+m*D*b)*(a-m*D*b) + (1+(m:ℤ)*D^2)*(m*b^2) := by unfold N;ring
    rw [id]
    exact dvd_add (dvd_mul_of_dvd_left pa _) (dvd_mul_of_dvd_left dd _)
  have pm : (1:ℤ) < m := by exact_mod_cast mp
  have pos : 0 < N := by
    unfold N
    rcases nz with ha|hb <;> positivity
  have smaller : N < (2*(h:ℤ)+1)*p := by
    unfold N m
    push_cast
    nlinarith only [ar,mul_le_mul_of_nonneg_left bs (show 0 ≤ (h:ℤ)+1 by positivity)]
  have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨q,eq⟩ := norm
  have qp : 0 < q := pos_of_mul_pos_right (eq ▸ pos) pp.le
  let k := q.toNat
  have qk : q=(k:ℤ) := (Int.toNat_of_nonneg qp.le).symm
  rw [qk] at eq
  have kl : 0 < k := by omega
  have ku : k < 2*h+1 := by
    rw [eq,mul_comm] at smaller
    exact_mod_cast (mul_lt_mul_iff_left₀ pp).mp smaller
  have small : N < 1+(m:ℤ)*D^2 := by
    have lt : p*k < F := lt_of_lt_of_le (by rw [pow_two];exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos) ub
    rw [eq]
    exact_mod_cast lt
  have cop : IsCoprime (p:ℤ) (k:ℤ) :=
    (hp.coprime_iff_not_dvd.mpr (fun d => (show k < p by omega).not_ge (Nat.le_of_dvd kl d))).isCoprime
  have kn : (k:ℤ) ∣ N := eq.symm ▸ dvd_mul_left _ _
  have t : (k:ℤ) ∣ 2*a^2 ∧ (k:ℤ) ∣ 2*a*b := by
    apply tab k kl ku a b
    simpa only [N,m,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using kn
  have aa : a ≠ 0 := by
    intro z
    rw [z,zero_add] at pa
    have pc : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases pc.dvd_or_dvd pa with bad|bad
    · have c := dvd_mul_of_dvd_left bad (D:ℤ)
      rw [mul_assoc,← pow_two] at c
      exact pc.not_dvd_one ((dvd_add_left c).mp dd)
    · have bl : 0 < b.natAbs := Int.natAbs_pos.mpr (nz.resolve_left (by simp [z]))
      have le := Nat.le_of_dvd bl (Int.natCast_dvd.mp bad)
      have b1 : (p:ℤ)^2 ≤ b^2 := by rw [← Int.natAbs_sq b];exact_mod_cast Nat.pow_le_pow_left le 2
      nlinarith only [b1,bs,show 1 ≤ (h:ℤ) by omega,show 2 ≤ (p:ℤ) by have := hp.two_le;omega,
        mul_le_mul_of_nonneg_right (show 1 ≤ (h:ℤ) by omega) (sq_nonneg b)]
  have bb : b ≠ 0 := by
    intro z
    rw [z,mul_zero,add_zero] at pa
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr aa) (Int.natCast_dvd.mp pa)
    have al : (p:ℤ)^2 ≤ a^2 := by rw [← Int.natAbs_sq a];exact_mod_cast Nat.pow_le_pow_left le 2
    nlinarith only [ar,al,mul_lt_mul_of_pos_right (show (h:ℤ)<p by omega) pp]
  have d1 : N ∣ 2*a*(a+(m:ℤ)*D*b) := by
    rw [eq]
    apply cop.mul_dvd (dvd_mul_of_dvd_right pa _)
    rw [show 2*a*(a+(m:ℤ)*D*b)=2*a^2+2*a*b*(m*D) by ring]
    exact dvd_add t.1 (dvd_mul_of_dvd_left t.2 _)
  have d2 : N ∣ 2*b*(a+(m:ℤ)*D*b) := by
    rw [eq]
    apply cop.mul_dvd (dvd_mul_of_dvd_right pa _)
    rw [show 2*b*(a+(m:ℤ)*D*b)=2*a*b+(2*N-2*a^2)*D by unfold N;ring]
    exact dvd_add t.2 (dvd_mul_of_dvd_left (dvd_sub (dvd_mul_of_dvd_right kn _) t.1) _)
  obtain ⟨u,v,e,l⟩ := reflected pm aa bb (show N=a^2+(m:ℤ)*b^2 from rfl) small d1 d2
  refine ⟨u.natAbs,v.natAbs,?_,?_⟩
  · rw [← Int.natAbs_sq u,← Int.natAbs_sq v] at e
    change u.natAbs^2+m*v.natAbs^2=1+m*D^2
    exact_mod_cast e
  · rw [← Int.natAbs_sq v] at l
    have l' : v.natAbs^2<D^2 := by exact_mod_cast l
    exact lt_of_not_ge (fun d => (not_le_of_gt l') (Nat.pow_le_pow_left d 2))

theorem parity {m D u v : ℕ} (mres : m%8=2 ∨ m%8=4 ∨ m%8=6)
    (eq : u^2+m*v^2=1+m*D^2) : u%2=1 ∧ v%2=D%2 := by
  have hm (t : ℕ) : t^2%8=0 ∨ t^2%8=1 ∨ t^2%8=4 := by
    rw [Nat.pow_mod t]
    have h := Nat.mod_lt t (by decide : 0 < 8)
    interval_cases (t%8) <;> decide
  have par (t : ℕ) : t^2%8%2=t%2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8),Nat.pow_mod]
    have h := Nat.mod_lt t (by decide : 0 < 2)
    interval_cases (t%2) <;> decide
  have e := congrArg (· % 8) eq
  rw [Nat.add_mod,Nat.add_mod 1,Nat.mul_mod,Nat.mul_mod m (D^2)] at e
  rw [← par u,← par v,← par D]
  have := hm u
  have := hm v
  have := hm D
  rcases mres with r|r|r <;> rw [r] at e <;> omega

theorem splitting {x D u v : ℕ} (eq : u^2+2*x*v^2=1+2*x*D^2)
    (lt : v < D) (par : u%2=1 ∧ v%2=D%2) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=D ∧ x*y*z=t*(t+1)/2 := by
  let y := (D-v)/2
  let z := (D+v)/2
  let t := u/2
  have h1 : D=y+z := by unfold y z;omega
  have h2 : z=y+v := by unfold y z;omega
  have h3 : u=2*t+1 := by unfold t;omega
  rw [h1,h2,h3] at eq
  have final : t*(t+1) = 2*(x*y*z) := by
    rw [h2];nlinarith only [eq]
  refine ⟨y,z,t,by omega,by omega,h1.symm,?_⟩
  rw [final,Nat.mul_div_cancel_left _ (by decide)]

theorem parameters (h : ℕ) (mem : h ∈ ([1,2,3,5,6,14,21] : List ℕ)) :
    0 < h ∧ (2*h+1).Prime ∧ (h*(h+1)%8=2 ∨ h*(h+1)%8=4 ∨ h*(h+1)%8=6) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem family (table : H1) {h x D : ℕ} (mem : h ∈ ([1,2,3,5,6,14,21] : List ℕ))
    (eq : 2*x=h*(h+1)) (pos : 0 < D) (composite : ¬ (1+2*x*D^2).Prime) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=D ∧ x*y*z=t*(t+1)/2 := by
  obtain ⟨hp,_,md⟩ := parameters h mem
  rw [eq] at composite
  obtain ⟨u,v,e,l⟩ := normD hp pos composite (table h mem)
  have a := parity md e
  rw [← eq] at e
  exact splitting e l a

-- The product identity here is from @PythonProgrammer77.
theorem necessary {x y z t : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (eq : x*y*z=t*(t+1)/2) : ¬ (1+2*x*(y+z)^2).Prime := by
  intro prime
  have ht : 2*(x*y*z)=t*(t+1) := by
    rw [eq];exact Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one t)
  have factor : (1+2*x*(y+z)^2) ∣ (t*(y+z)+y)*(t*(y+z)+z) := by
    refine ⟨y*z,?_⟩
    calc
      _ = t*(t+1)*(y+z)^2+y*z := by ring
      _ = _ := by rw [← ht];ring
  have t2 : t^2 ≤ x*(y+z)^2 := by
    nlinarith only [ht,Nat.mul_le_mul_left x (show 2*y*z ≤ (y+z)^2 by nlinarith),Nat.zero_le t]
  have ts : t ≤ x*(y+z) := by
    have top : x*(y+z)^2 ≤ (x*(y+z))^2 := by
      nlinarith only [Nat.le_mul_of_pos_left (x*(y+z)^2) hx]
    exact le_of_not_gt fun h => (t2.trans top).not_gt (Nat.pow_lt_pow_left h (by decide))
  have mul := Nat.mul_le_mul_right (y+z) ts
  have sq : y+z ≤ x*(y+z)^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hx)
  rcases prime.dvd_mul.mp factor with d|d
  · have := Nat.le_of_dvd (by omega) d
    nlinarith
  · have := Nat.le_of_dvd (by omega) d
    nlinarith

theorem criterion (tab : H1) {h x D : ℕ} (mem : h ∈ ([1,2,3,5,6,14,21] : List ℕ))
    (eq : 2*x=h*(h+1)) (pos : 0 < D) :
    (∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y+z=D ∧ x*y*z=t*(t+1)/2) ↔
      ¬ (1+2*x*D^2).Prime := by
  refine ⟨?_,family tab mem eq pos⟩
  rintro ⟨y,z,t,hy,yz,rfl,e⟩
  have hp := (parameters h mem).1
  exact necessary (by nlinarith) hy (by omega) e

theorem main : H1 → H2 → OMA.R_oeis_a230596_R2.H2 := by
  intro table residual n lo B input
  by_contra absent
  apply absent
  apply residual n lo input
  intro h mem x eq small
  by_cases good : (1+2*x*(n-x)^2).Prime
  · exact Or.inl good
  obtain ⟨hp,prime,_⟩ := parameters h mem
  obtain ⟨y,z,t,hy,yz,sm,prod⟩ := (criterion table mem eq (by omega : 0 < n-x)).mpr good
  by_cases xsmall : x ≤ y
  · have x0 : 0 < x := by nlinarith
    exact False.elim (absent ⟨x,y,z,2*h+1,t,x0,xsmall,yz,by omega,prod,prime,
      by omega,by nlinarith only [eq]⟩)
  right
  refine ⟨y,hy,by omega,by omega,2*t+1,?_⟩
  rw [show n-x-y=z by omega]
  have e : 2*(x*y*z)=t*(t+1) := by
    rw [prod];exact Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one t)
  nlinarith only [e]

end OMA.R_oeis_a230596_R2_H2_R1
