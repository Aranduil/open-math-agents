import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H2_R1_H1_R1

namespace OMA_HL_H2_H1

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | k + 1, lo, f => allPow2 k lo f && allPow2 k (lo + 2 ^ k) f

private lemma allPow2_spec (k lo : ℕ) (f : ℕ → Bool) (h : allPow2 k lo f = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true := by
  induction k generalizing lo with
  | zero =>
    intro n h1 h2
    have : n = lo := by omega
    subst this; exact h
  | succ k ih =>
    unfold allPow2 at h
    rw [Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : n < lo + 2 ^ k
    · exact ih lo h.1 n h1 hlt
    · exact ih (lo + 2 ^ k) h.2 n (by omega) (by omega)

private lemma allPow2_of_forall (k lo : ℕ) (f : ℕ → Bool)
    (h : ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true) : allPow2 k lo f = true := by
  induction k generalizing lo with
  | zero => exact h lo le_rfl (by omega)
  | succ k ih =>
    unfold allPow2
    rw [Bool.and_eq_true]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    exact ⟨ih lo (fun n h1 h2 => h n h1 (by omega)),
           ih (lo + 2 ^ k) (fun n h1 h2 => h n (by omega) (by omega))⟩

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && allPow2 5 2 fun d => decide (n < d * d) || n % d != 0

private lemma isPrimeB_iff {n : ℕ} (hn : n < 1156) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeB at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_le : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hmf_lt : n.minFac < 2 + 2 ^ 5 := by
      by_contra hge
      have h1 : 34 ≤ n.minFac := by omega
      have h2 : 34 * 34 ≤ n.minFac * n.minFac := Nat.mul_le_mul h1 h1
      omega
    have hchk := allPow2_spec 5 2 _ h.2 n.minFac hmf_p.two_le hmf_lt
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    rcases hchk with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    unfold isPrimeB
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, allPow2_of_forall 5 2 _ fun d hd1 _ => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private inductive PiTree where
  | lf (v : ℕ)
  | nd (m : ℕ) (l r : PiTree)

private def PiTree.get : PiTree → ℕ → ℕ
  | .lf v, _ => v
  | .nd m l r, n => if n < m then l.get n else r.get n

private def piT : PiTree :=
  (.nd 150 (.nd 75 (.nd 37 (.nd 18 (.nd 9 (.nd 4 (.nd 2 (.nd 1 (.lf 0) (.lf 0)) (.nd 3 (.lf 1) (.lf 2))) (.nd 6 (.nd 5 (.lf 2) (.lf 3)) (.nd 7 (.lf 3) (.nd 8 (.lf 4) (.lf 4))))) (.nd 13 (.nd 11 (.nd 10 (.lf 4) (.lf 4)) (.nd 12 (.lf 5) (.lf 5))) (.nd 15 (.nd 14 (.lf 6) (.lf 6)) (.nd 16 (.lf 6) (.nd 17 (.lf 6) (.lf 7)))))) (.nd 27 (.nd 22 (.nd 20 (.nd 19 (.lf 7) (.lf 8)) (.nd 21 (.lf 8) (.lf 8))) (.nd 24 (.nd 23 (.lf 8) (.lf 9)) (.nd 25 (.lf 9) (.nd 26 (.lf 9) (.lf 9))))) (.nd 32 (.nd 29 (.nd 28 (.lf 9) (.lf 9)) (.nd 30 (.lf 10) (.nd 31 (.lf 10) (.lf 11)))) (.nd 34 (.nd 33 (.lf 11) (.lf 11)) (.nd 35 (.lf 11) (.nd 36 (.lf 11) (.lf 11))))))) (.nd 56 (.nd 46 (.nd 41 (.nd 39 (.nd 38 (.lf 12) (.lf 12)) (.nd 40 (.lf 12) (.lf 12))) (.nd 43 (.nd 42 (.lf 13) (.lf 13)) (.nd 44 (.lf 14) (.nd 45 (.lf 14) (.lf 14))))) (.nd 51 (.nd 48 (.nd 47 (.lf 14) (.lf 15)) (.nd 49 (.lf 15) (.nd 50 (.lf 15) (.lf 15)))) (.nd 53 (.nd 52 (.lf 15) (.lf 15)) (.nd 54 (.lf 16) (.nd 55 (.lf 16) (.lf 16)))))) (.nd 65 (.nd 60 (.nd 58 (.nd 57 (.lf 16) (.lf 16)) (.nd 59 (.lf 16) (.lf 17))) (.nd 62 (.nd 61 (.lf 17) (.lf 18)) (.nd 63 (.lf 18) (.nd 64 (.lf 18) (.lf 18))))) (.nd 70 (.nd 67 (.nd 66 (.lf 18) (.lf 18)) (.nd 68 (.lf 19) (.nd 69 (.lf 19) (.lf 19)))) (.nd 72 (.nd 71 (.lf 19) (.lf 20)) (.nd 73 (.lf 20) (.nd 74 (.lf 21) (.lf 21)))))))) (.nd 112 (.nd 93 (.nd 84 (.nd 79 (.nd 77 (.nd 76 (.lf 21) (.lf 21)) (.nd 78 (.lf 21) (.lf 21))) (.nd 81 (.nd 80 (.lf 22) (.lf 22)) (.nd 82 (.lf 22) (.nd 83 (.lf 22) (.lf 23))))) (.nd 88 (.nd 86 (.nd 85 (.lf 23) (.lf 23)) (.nd 87 (.lf 23) (.lf 23))) (.nd 90 (.nd 89 (.lf 23) (.lf 24)) (.nd 91 (.lf 24) (.nd 92 (.lf 24) (.lf 24)))))) (.nd 102 (.nd 97 (.nd 95 (.nd 94 (.lf 24) (.lf 24)) (.nd 96 (.lf 24) (.lf 24))) (.nd 99 (.nd 98 (.lf 25) (.lf 25)) (.nd 100 (.lf 25) (.nd 101 (.lf 25) (.lf 26))))) (.nd 107 (.nd 104 (.nd 103 (.lf 26) (.lf 27)) (.nd 105 (.lf 27) (.nd 106 (.lf 27) (.lf 27)))) (.nd 109 (.nd 108 (.lf 28) (.lf 28)) (.nd 110 (.lf 29) (.nd 111 (.lf 29) (.lf 29))))))) (.nd 131 (.nd 121 (.nd 116 (.nd 114 (.nd 113 (.lf 29) (.lf 30)) (.nd 115 (.lf 30) (.lf 30))) (.nd 118 (.nd 117 (.lf 30) (.lf 30)) (.nd 119 (.lf 30) (.nd 120 (.lf 30) (.lf 30))))) (.nd 126 (.nd 123 (.nd 122 (.lf 30) (.lf 30)) (.nd 124 (.lf 30) (.nd 125 (.lf 30) (.lf 30)))) (.nd 128 (.nd 127 (.lf 30) (.lf 31)) (.nd 129 (.lf 31) (.nd 130 (.lf 31) (.lf 31)))))) (.nd 140 (.nd 135 (.nd 133 (.nd 132 (.lf 32) (.lf 32)) (.nd 134 (.lf 32) (.lf 32))) (.nd 137 (.nd 136 (.lf 32) (.lf 32)) (.nd 138 (.lf 33) (.nd 139 (.lf 33) (.lf 34))))) (.nd 145 (.nd 142 (.nd 141 (.lf 34) (.lf 34)) (.nd 143 (.lf 34) (.nd 144 (.lf 34) (.lf 34)))) (.nd 147 (.nd 146 (.lf 34) (.lf 34)) (.nd 148 (.lf 34) (.nd 149 (.lf 34) (.lf 35))))))))) (.nd 225 (.nd 187 (.nd 168 (.nd 159 (.nd 154 (.nd 152 (.nd 151 (.lf 35) (.lf 36)) (.nd 153 (.lf 36) (.lf 36))) (.nd 156 (.nd 155 (.lf 36) (.lf 36)) (.nd 157 (.lf 36) (.nd 158 (.lf 37) (.lf 37))))) (.nd 163 (.nd 161 (.nd 160 (.lf 37) (.lf 37)) (.nd 162 (.lf 37) (.lf 37))) (.nd 165 (.nd 164 (.lf 38) (.lf 38)) (.nd 166 (.lf 38) (.nd 167 (.lf 38) (.lf 39)))))) (.nd 177 (.nd 172 (.nd 170 (.nd 169 (.lf 39) (.lf 39)) (.nd 171 (.lf 39) (.lf 39))) (.nd 174 (.nd 173 (.lf 39) (.lf 40)) (.nd 175 (.lf 40) (.nd 176 (.lf 40) (.lf 40))))) (.nd 182 (.nd 179 (.nd 178 (.lf 40) (.lf 40)) (.nd 180 (.lf 41) (.nd 181 (.lf 41) (.lf 42)))) (.nd 184 (.nd 183 (.lf 42) (.lf 42)) (.nd 185 (.lf 42) (.nd 186 (.lf 42) (.lf 42))))))) (.nd 206 (.nd 196 (.nd 191 (.nd 189 (.nd 188 (.lf 42) (.lf 42)) (.nd 190 (.lf 42) (.lf 42))) (.nd 193 (.nd 192 (.lf 43) (.lf 43)) (.nd 194 (.lf 44) (.nd 195 (.lf 44) (.lf 44))))) (.nd 201 (.nd 198 (.nd 197 (.lf 44) (.lf 45)) (.nd 199 (.lf 45) (.nd 200 (.lf 46) (.lf 46)))) (.nd 203 (.nd 202 (.lf 46) (.lf 46)) (.nd 204 (.lf 46) (.nd 205 (.lf 46) (.lf 46)))))) (.nd 215 (.nd 210 (.nd 208 (.nd 207 (.lf 46) (.lf 46)) (.nd 209 (.lf 46) (.lf 46))) (.nd 212 (.nd 211 (.lf 46) (.lf 47)) (.nd 213 (.lf 47) (.nd 214 (.lf 47) (.lf 47))))) (.nd 220 (.nd 217 (.nd 216 (.lf 47) (.lf 47)) (.nd 218 (.lf 47) (.nd 219 (.lf 47) (.lf 47)))) (.nd 222 (.nd 221 (.lf 47) (.lf 47)) (.nd 223 (.lf 47) (.nd 224 (.lf 48) (.lf 48)))))))) (.nd 263 (.nd 244 (.nd 234 (.nd 229 (.nd 227 (.nd 226 (.lf 48) (.lf 48)) (.nd 228 (.lf 49) (.lf 49))) (.nd 231 (.nd 230 (.lf 50) (.lf 50)) (.nd 232 (.lf 50) (.nd 233 (.lf 50) (.lf 51))))) (.nd 239 (.nd 236 (.nd 235 (.lf 51) (.lf 51)) (.nd 237 (.lf 51) (.nd 238 (.lf 51) (.lf 51)))) (.nd 241 (.nd 240 (.lf 52) (.lf 52)) (.nd 242 (.lf 53) (.nd 243 (.lf 53) (.lf 53)))))) (.nd 253 (.nd 248 (.nd 246 (.nd 245 (.lf 53) (.lf 53)) (.nd 247 (.lf 53) (.lf 53))) (.nd 250 (.nd 249 (.lf 53) (.lf 53)) (.nd 251 (.lf 53) (.nd 252 (.lf 54) (.lf 54))))) (.nd 258 (.nd 255 (.nd 254 (.lf 54) (.lf 54)) (.nd 256 (.lf 54) (.nd 257 (.lf 54) (.lf 55)))) (.nd 260 (.nd 259 (.lf 55) (.lf 55)) (.nd 261 (.lf 55) (.nd 262 (.lf 55) (.lf 55))))))) (.nd 282 (.nd 272 (.nd 267 (.nd 265 (.nd 264 (.lf 56) (.lf 56)) (.nd 266 (.lf 56) (.lf 56))) (.nd 269 (.nd 268 (.lf 56) (.lf 56)) (.nd 270 (.lf 57) (.nd 271 (.lf 57) (.lf 58))))) (.nd 277 (.nd 274 (.nd 273 (.lf 58) (.lf 58)) (.nd 275 (.lf 58) (.nd 276 (.lf 58) (.lf 58)))) (.nd 279 (.nd 278 (.lf 59) (.lf 59)) (.nd 280 (.lf 59) (.nd 281 (.lf 59) (.lf 60)))))) (.nd 291 (.nd 286 (.nd 284 (.nd 283 (.lf 60) (.lf 61)) (.nd 285 (.lf 61) (.lf 61))) (.nd 288 (.nd 287 (.lf 61) (.lf 61)) (.nd 289 (.lf 61) (.nd 290 (.lf 61) (.lf 61))))) (.nd 296 (.nd 293 (.nd 292 (.lf 61) (.lf 61)) (.nd 294 (.lf 62) (.nd 295 (.lf 62) (.lf 62)))) (.nd 298 (.nd 297 (.lf 62) (.lf 62)) (.nd 299 (.lf 62) (.nd 300 (.lf 62) (.lf 62))))))))))

private lemma piT_zero : piT.get 0 = 0 := by decide

private lemma piT_step :
    allPow2 9 0 (fun n =>
      decide (300 ≤ n) || piT.get (n + 1) == piT.get n + if isPrimeB (n + 1) then 1 else 0) = true := by decide

private lemma piT_eq (n : ℕ) (hn : n ≤ 300) : piT.get n = Nat.primeCounting n := by
  induction n with
  | zero =>
    rw [piT_zero]
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.not_prime_zero]
  | succ n ih =>
    have hstep := allPow2_spec 9 0 _ piT_step n (Nat.zero_le n) (by omega)
    simp only [decide_eq_false (by omega : ¬ 300 ≤ n), Bool.false_or, beq_iff_eq] at hstep
    rw [hstep, ih (by omega)]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    by_cases hp : (n + 1).Prime
    · have hpb : isPrimeB (n + 1) = true := (isPrimeB_iff (by omega)).mpr hp
      simp [hp, hpb]
    · have hpb : isPrimeB (n + 1) = false := by
        cases h : isPrimeB (n + 1)
        · rfl
        · exact absurd ((isPrimeB_iff (by omega)).mp h) hp
      simp [hp, hpb]

private def checkAll : Bool :=
  allPow2 6 0 fun dx =>
    decide (41 ≤ dx) ||
    allPow2 6 0 fun dy =>
      decide (41 ≤ dy) ||
      let x := 70 + 2 * dx
      let y := 69 + 2 * dy
      decide (x ≤ y) || decide (piT.get (x + y) ≤ piT.get x + piT.get y)

private lemma checkAll_ok : checkAll = true := by decide

end OMA_HL_H2_H1

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H2_R1_H1_R1.H1 := by
  intro x y hxhi hylo hy2 hx2 hxy _ _ _ _
  have hx := OMA_HL_H2_H1.allPow2_spec 6 0 _ OMA_HL_H2_H1.checkAll_ok ((x - 70) / 2) (Nat.zero_le _) (by omega)
  simp only [decide_eq_false (by omega : ¬ 41 ≤ (x - 70) / 2), Bool.false_or] at hx
  have hy := OMA_HL_H2_H1.allPow2_spec 6 0 _ hx ((y - 69) / 2) (Nat.zero_le _) (by omega)
  have hx_eq : 70 + 2 * ((x - 70) / 2) = x := by omega
  have hy_eq : 69 + 2 * ((y - 69) / 2) = y := by omega
  simp only [decide_eq_false (by omega : ¬ 41 ≤ (y - 69) / 2), Bool.false_or,
    hx_eq, hy_eq, Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with hle | hineq
  · omega
  · rw [← OMA_HL_H2_H1.piT_eq (x + y) (by omega), ← OMA_HL_H2_H1.piT_eq x (by omega), ← OMA_HL_H2_H1.piT_eq y (by omega)]
    exact hineq
