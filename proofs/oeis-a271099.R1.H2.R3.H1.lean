import OMAReductions.R_oeis_a271099_R1_H2_R3

/-!
For A271099 the fifth coordinate can be fixed in advance.
The four remaining cubes give a linear polynomial of slope 6 on an
integer line. We combine it with a small table modulo 18, then lift
through factors of 2 and 3 together by changing only the first coordinate.
The first coordinate can always be kept congruent to 1 modulo 6.
-/

namespace CubeSlices

def F (u v x y : ℤ) : ℤ := u^3 + v^3 + 2*x^3 + 2*y^3

lemma congrF {q u v x y a b c d : ℤ}
    (hu : u ≡ a [ZMOD q]) (hv : v ≡ b [ZMOD q])
    (hx : x ≡ c [ZMOD q]) (hy : y ≡ d [ZMOD q]) :
    F u v x y ≡ F a b c d [ZMOD q] :=
  (((hu.pow 3).add (hv.pow 3)).add ((hx.pow 3).mul_left 2)).add ((hy.pow 3).mul_left 2)

lemma line (s : ℤ) : F (2*s+1) (-2*s) (s-1) (-s-1) = 6*s-3 := by
  unfold F
  ring

lemma seed (t : ℤ) : ∃ v x y : ℤ, F 1 v x y ≡ t [ZMOD 18] := by
  have table : ∀ r : Fin 18, ∃ v : Fin 18, ∃ x y : Fin 3,
      F 1 v.val x.val y.val ≡ (r.val : ℤ) [ZMOD 18] := by decide +kernel
  have lo : 0 ≤ t % 18 := Int.emod_nonneg _ (by decide)
  have hi : t % 18 < 18 := Int.emod_lt_of_pos _ (by decide)
  obtain ⟨v,x,y,h⟩ := table ⟨(t % 18).toNat, by omega⟩
  refine ⟨v.val, x.val, y.val, h.trans ?_⟩
  change ((t % 18).toNat : ℤ) ≡ t [ZMOD 18]
  rw [Int.toNat_of_nonneg lo]
  exact Int.mod_modEq _ _

def Rep (m t : ℤ) : Prop :=
  ∃ u v x y : ℤ, u ≡ 1 [ZMOD 6] ∧ F u v x y ≡ t [ZMOD 18*m]

lemma start {m : ℕ} (hm : Nat.Coprime 18 m) (t : ℤ) : Rep m t := by
  obtain ⟨r,hr⟩ := Int.mod_coprime hm
  norm_num at hr
  let s := 3*r*(t+3)
  have hline : F (2*s+1) (-2*s) (s-1) (-s-1) ≡ t [ZMOD (m : ℤ)] := by
    rw [line, show 6*s-3 = 18*r*(t+3)-3 by unfold s; ring]
    simpa using (hr.mul_right (t+3)).sub (Int.ModEq.refl (n := (m : ℤ)) 3)
  have glue (a b : ℤ) : ∃ c : ℤ, c ≡ a [ZMOD 18] ∧ c ≡ b [ZMOD (m : ℤ)] := by
    refine ⟨a + 18*r*(b-a), Int.modEq_iff_dvd.mpr ⟨-r*(b-a), by ring⟩, ?_⟩
    convert (hr.mul_right (b-a)).add_left a using 1
    ring
  obtain ⟨v,x,y,h⟩ := seed t
  obtain ⟨u',hu,gu⟩ := glue 1 (2*s+1)
  obtain ⟨v',hv,gv⟩ := glue v (-2*s)
  obtain ⟨x',hx,gx⟩ := glue x (s-1)
  obtain ⟨y',hy,gy⟩ := glue y (-s-1)
  refine ⟨u',v',x',y',hu.of_dvd (by decide : (6:ℤ) ∣ 18), ?_⟩
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hm)).mp
  exact ⟨(congrF hu hv hx hy).trans h, (congrF gu gv gx gy).trans hline⟩

/-- One correction lifts from modulus 18m to modulus 108m.
Its linear term is 18md times a square congruent to 1 modulo 6. -/
lemma liftSix {m t : ℤ} (h : Rep m t) : Rep (6*m) t := by
  obtain ⟨u,v,x,y,hu,hF⟩ := h
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp hF
  have ht : t = F u v x y + 18*m*d := by linear_combination hd
  refine ⟨u + 6*m*d,v,x,y, ?_, ?_⟩
  · exact (Int.modEq_iff_dvd.mpr ⟨-m*d, by ring⟩ : u+6*m*d ≡ u [ZMOD 6]).trans hu
  · obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hu.symm
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-d*k*(u+1) - m*d^2*u - 2*m^2*d^3, ?_⟩
    rw [ht, show u = 1+6*k by omega]
    unfold F
    ring

lemma restrict {m n t : ℤ} (hd : n ∣ m) (h : Rep m t) : Rep n t := by
  obtain ⟨u,v,x,y,hu,hF⟩ := h
  exact ⟨u,v,x,y,hu,hF.of_dvd (mul_dvd_mul_left 18 hd)⟩

theorem allModuli (t : ℤ) (m : ℕ) (hm : 0 < m) : Rep m t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₂ : 2 ∣ m
    · obtain ⟨k,rfl⟩ := h₂
      have h := liftSix (ih k (by omega) (by omega))
      exact restrict (by push_cast; exact ⟨3, by ring⟩) h
    by_cases h₃ : 3 ∣ m
    · obtain ⟨k,rfl⟩ := h₃
      have h := liftSix (ih k (by omega) (by omega))
      exact restrict (by push_cast; exact ⟨2, by ring⟩) h
    have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr h₂
    have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr h₃
    exact start (show Nat.Coprime (2*3*3) m from (h2.mul_left h3).mul_left h3) t

lemma representative {q : ℤ} (hq : 0 < q) (a : ℤ) :
    ∃ b : ℕ, (b : ℤ) ≡ a [ZMOD q] := by
  refine ⟨(a % q).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')]
  exact Int.mod_modEq _ _

theorem prescribed (m : ℕ) (hm : 0 < m) (n z : ℕ) :
    ∃ u v x y : ℕ, u ≡ 1 [MOD 6] ∧
      u^3 + v^3 + 2*x^3 + 2*y^3 + 3*z^3 ≡ n [MOD m] := by
  obtain ⟨a,b,c,d,ha,h⟩ := allModuli ((n : ℤ) - 3*(z : ℤ)^3) m hm
  have hq : 0 < 18*(m : ℤ) := by positivity
  obtain ⟨u,hu⟩ := representative hq a
  obtain ⟨v,hv⟩ := representative hq b
  obtain ⟨x,hx⟩ := representative hq c
  obtain ⟨y,hy⟩ := representative hq d
  refine ⟨u,v,x,y,Int.natCast_modEq_iff.mp ?_,Int.natCast_modEq_iff.mp ?_⟩
  · push_cast
    exact (hu.of_dvd (dvd_mul_of_dvd_left (by decide : (6:ℤ) ∣ 18) _)).trans ha
  · push_cast
    have g := ((congrF hu hv hx hy).trans h).of_dvd (dvd_mul_left (m:ℤ) 18)
    have hg := g.add_right (3*(z:ℤ)^3)
    rw [sub_add_cancel] at hg
    exact hg

end CubeSlices

theorem OMA.solution : OMA.R_oeis_a271099_R1_H2_R3.H1 := by
  intro m hm n z
  obtain ⟨u,v,x,y,_,h⟩ := CubeSlices.prescribed m hm n z
  exact ⟨u,v,x,y,h⟩
