import OMAReductions.R_oeis_a230596_R2_H1_R2

/-
# Short norm vectors on a chain of squarefree divisors

Credit: @retiredrats
Source: https://oeis.org/A230596

For every divisor d choose z=a+b√(-m) in the congruence lattice
a+mDb=0 (mod d) with 0 < N(z) = d*k ≤ K*d. Store only
(k, a mod k, b mod k). At matching indices with l|r, divide
z_r times the conjugate of z_l by lk. Coprimality makes both
coordinates integral. The quotient has norm r/l, is correctly
oriented, and cannot be real since r is squarefree.
-/

namespace DivisorChain
theorem lattice (h p D : ℕ) (hp : 0 < p) (pos : 0 < h) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a^2 ≤ (h:ℤ)*p ∧ (h:ℤ)*b^2 ≤ p ∧
      (p:ℤ) ∣ a+(h:ℤ)*(h+1)*D*b := by
  let r := (h*p).sqrt
  let s := (p/h).sqrt
  have rb : r^2 ≤ h*p := by rw [pow_two];exact Nat.sqrt_le _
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
  let _ : NeZero p := ⟨hp.ne'⟩
  let f : (Fin (r+1) × Fin (s+1)) → ZMod p := fun u => (u.1.val:ZMod p) + m*u.2.val
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [ZMod.card,Fintype.card_prod,Fintype.card_fin] using card)
  let a : ℤ := i.val-k.val
  let b : ℤ := j.val-l.val
  have aa : a.natAbs ≤ r := by unfold a;omega
  have bb : b.natAbs ≤ s := by unfold b;omega
  have ar : a.natAbs^2≤h*p := le_trans (Nat.pow_le_pow_left aa 2) rb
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

theorem short (h p D : ℕ) (lo : 1 < p) (pos : 0 < h) (dv : p ∣ 1+h*(h+1)*D^2) :
    ∃ (k : ℕ) (a b : ℤ), 0 < k ∧ k ≤ 2*h+1 ∧ a^2+(h:ℤ)*(h+1)*b^2=(p:ℤ)*k ∧
      (p:ℤ) ∣ a+(h:ℤ)*(h+1)*D*b := by
  obtain ⟨a,b,nz,ar,bs,pa⟩ := lattice h p D (by omega) pos
  let m : ℤ := h*(h+1:ℤ)
  have dd : (p:ℤ) ∣ 1+m*D^2 := by unfold m;exact_mod_cast dv
  change (p:ℤ) ∣ a+m*D*b at pa
  let N := a^2+m*b^2
  have d : (p:ℤ) ∣ N := by
    rw [show N=(a+m*D*b)*(a-m*D*b)+(1+m*D^2)*(m*b^2) by unfold N;ring]
    exact dvd_add (dvd_mul_of_dvd_left pa _) (dvd_mul_of_dvd_left dd _)
  have mp : 0 < m := by unfold m;positivity
  have pn : 0 < N := by unfold N;rcases nz with ha|hb <;> positivity
  have small : N ≤ (2*(h:ℤ)+1)*p := by
    unfold N m
    nlinarith only [ar,mul_le_mul_of_nonneg_left bs (show 0 ≤ (h:ℤ)+1 by positivity)]
  obtain ⟨z,eq⟩ := d
  have pp : (0:ℤ)<p := by omega
  have pz := pos_of_mul_pos_right (show 0 < (p:ℤ)*z by omega) pp.le
  rw [eq,mul_comm] at small
  have sz := (mul_le_mul_iff_left₀ pp).mp small
  refine ⟨z.toNat,a,b,by omega,by omega,?_,pa⟩
  rw [Int.toNat_of_nonneg pz.le]
  exact eq

theorem divide {l r k m D : ℕ} {a b c d : ℤ}
    (hl : 1 < l) (lt : l < r) (div : l ∣ r) (sf : Squarefree r)
    (fr : r ∣ 1+m*D^2) (kl : 0 < k) (co : r.Coprime k)
    (na : a^2+(m:ℤ)*b^2=(l:ℤ)*k) (nc : c^2+(m:ℤ)*d^2=(r:ℤ)*k)
    (ca : (l:ℤ) ∣ a+(m:ℤ)*D*b) (cc : (r:ℤ) ∣ c+(m:ℤ)*D*d)
    (ac : a ≡ c [ZMOD k]) (bd : b ≡ d [ZMOD k]) :
    ∃ (q : ℕ) (u v : ℤ), 1 < q ∧ q < 1+m*D^2 ∧ q ∣ 1+m*D^2 ∧ v ≠ 0 ∧
      u^2+(m:ℤ)*v^2=q ∧ (q:ℤ) ∣ u+(m:ℤ)*D*v := by
  let A := a*c+(m:ℤ)*b*d
  let B := a*d-b*c
  have cf : (r:ℤ) ∣ 1+(m:ℤ)*D^2 := by exact_mod_cast fr
  have cd : (r:ℤ) ∣ (D:ℤ)*c-d := by
    rw [show (D:ℤ)*c-d=D*(c+(m:ℤ)*D*d)-(1+(m:ℤ)*D^2)*d by ring]
    exact dvd_sub (dvd_mul_of_dvd_right cc _) (dvd_mul_of_dvd_left cf _)
  have lr : (l:ℤ) ∣ r := by exact_mod_cast div
  have al : (l:ℤ) ∣ A := by
    rw [show A=(a+(m:ℤ)*D*b)*c-m*b*((D:ℤ)*c-d) by unfold A;ring]
    exact dvd_sub (dvd_mul_of_dvd_left ca _) (dvd_mul_of_dvd_right (dvd_trans lr cd) _)
  have bl : (l:ℤ) ∣ B := by
    rw [show B=(a+(m:ℤ)*D*b)*d-b*(c+(m:ℤ)*D*d) by unfold B;ring]
    exact dvd_sub (dvd_mul_of_dvd_left ca _) (dvd_mul_of_dvd_right (dvd_trans lr cc) _)
  have ak : (k:ℤ) ∣ A := by
    unfold A
    apply ((ac.mul_right c).add ((bd.mul_left m).mul_right d)).dvd_iff.mpr
    rw [← pow_two,mul_assoc,← pow_two,nc]
    exact dvd_mul_left _ _
  have bk : (k:ℤ) ∣ B := by
    unfold B
    apply ((ac.mul_right d).sub (bd.mul_right c)).dvd_iff.mpr
    rw [mul_comm d c,sub_self]
    exact dvd_zero _
  have cop : IsCoprime (l:ℤ) k := (co.of_dvd_left div).isCoprime
  obtain ⟨u,eu⟩ := cop.mul_dvd al ak
  obtain ⟨v,ev⟩ := cop.mul_dvd bl bk
  have orient : (r:ℤ) ∣ A+(m:ℤ)*D*B := by
    rw [show A+(m:ℤ)*D*B=a*(c+(m:ℤ)*D*d)-m*b*((D:ℤ)*c-d) by unfold A B;ring]
    exact dvd_sub (dvd_mul_of_dvd_right cc _) (dvd_mul_of_dvd_right cd _)
  have dk : (r:ℤ)*k ∣ A+(m:ℤ)*D*B :=
    co.isCoprime.mul_dvd orient (dvd_add ak (dvd_mul_of_dvd_right bk _))
  have prod : A^2+(m:ℤ)*B^2=((l:ℤ)*k)*((r:ℤ)*k) := by
    rw [← na,← nc]
    unfold A B
    ring
  obtain ⟨q,rfl⟩ := div
  have qpos : 1 < q := by
    by_contra! notgt
    have := Nat.mul_le_mul_left l notgt
    omega
  have top := Nat.le_of_dvd (by positivity) fr
  have qsmall : q < 1+m*D^2 :=
    lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right hl (show 0<q by omega)) top
  have nz : (l:ℤ)*k ≠ 0 := by positivity
  have uv : u^2+(m:ℤ)*v^2=q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    rw [eu,ev,Nat.cast_mul] at prod
    linear_combination prod
  have vne : v ≠ 0 := by
    intro e
    have sq : u.natAbs*u.natAbs=q := by
      rw [e,zero_pow two_ne_zero,mul_zero,add_zero,← Int.natAbs_sq u] at uv
      rw [← pow_two];exact_mod_cast uv
    have h := Nat.isUnit_iff.mp (sf u.natAbs (by rw [sq];exact dvd_mul_left _ _))
    nlinarith
  refine ⟨q,u,v,qpos,qsmall,dvd_trans (dvd_mul_left q l) fr,vne,uv,?_⟩
  apply Int.dvd_of_mul_dvd_mul_left nz
  rw [eu,ev,Nat.cast_mul] at dk
  convert dk using 1 <;> ring

theorem collide (h D : ℕ) (pos : 0 < h)
    (d : Fin ((2*h+1)^3+1) → ℕ) (inc : StrictMono d)
    (div : ∀ i j, i < j → d i ∣ d j)
    (good : ∀ i, 1 < d i ∧ Squarefree (d i) ∧ (d i).Coprime (2*h+1).factorial ∧
        d i ∣ 1+h*(h+1)*D^2) :
    ∃ (q : ℕ) (A B : ℤ), 1 < q ∧ q < 1+h*(h+1)*D^2 ∧ q ∣ 1+h*(h+1)*D^2 ∧ B ≠ 0 ∧
      A^2+(h:ℤ)*(h+1)*B^2=q ∧ (q:ℤ) ∣ A+(h:ℤ)*(h+1)*D*B := by
  let K := 2*h+1
  let I := Fin (K^3+1)
  choose k a b spec using fun i : I => short h (d i) D (good i).1 pos (good i).2.2.2
  let residue (f : I → ℤ) (i : I) : Fin K :=
    ⟨(f i % (k i:ℤ)).toNat,by
      have pk : (0:ℤ)<k i := by exact_mod_cast (spec i).1
      have := Int.emod_lt_of_pos (f i) pk
      have : k i ≤ K := (spec i).2.1
      omega⟩
  let tag (i : I) : Fin K × Fin K × Fin K :=
    (⟨k i-1,by have : k i ≤ K := (spec i).2.1;omega⟩,residue a i,residue b i)
  have same : ∃ i j : I, i < j ∧ tag i=tag j := by
    obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt tag
      (by simp only [I,Fintype.card_prod,Fintype.card_fin];rw [show K^3=K*(K*K) by ring];omega)
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  obtain ⟨i,j,ij,e⟩ := same
  have si := spec i
  have sj := spec j
  have vals : k i-1=k j-1 := congrArg (fun t => t.1.val) e
  have kj : k j=k i := by omega
  have co := Nat.Coprime.of_dvd_right (Nat.dvd_factorial si.1 si.2.1) (good j).2.2.1
  have congr (f : I → ℤ) (c : residue f i=residue f j) :
      f i ≡ f j [ZMOD k i] := by
    have g : (f i % (k i:ℤ)).toNat=(f j % (k j:ℤ)).toNat := congrArg Fin.val c
    rw [kj] at g
    have nz : (k i:ℤ) ≠ 0 := by omega
    have l := Int.emod_nonneg (f i) nz
    have r := Int.emod_nonneg (f j) nz
    exact show f i % (k i:ℤ) = f j % (k i:ℤ) by omega
  have ac := congr a (congrArg (fun t => t.2.1) e)
  have bd := congr b (congrArg (fun t => t.2.2) e)
  rw [kj] at sj
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
    divide (m:=h*(h+1)) (D:=D) (a:=a i) (b:=b i) (c:=a j) (d:=b j)
      (good i).1 (inc ij) (div i j ij) (good j).2.1 (good j).2.2.2 si.1 co
      (by push_cast;exact si.2.2.1) (by push_cast;exact sj.2.2.1)
      (by push_cast;exact si.2.2.2) (by push_cast;exact sj.2.2.2) ac bd

end DivisorChain

theorem OMA.solution : OMA.R_oeis_a230596_R2_H1_R2.H1 :=
  fun h D pos _ => DivisorChain.collide h D pos
