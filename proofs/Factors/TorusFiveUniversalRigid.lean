import TorusLinearThreshold

namespace Torus.Ovals
open Tall Repeat
variable {m n p q r s a b : ℕ}

theorem padding (co : (m*n).Coprime s) (h : Rigid m p n) : Rigid m p (n*s) := by
  intro S Y arc size good
  refine h S Y arc size ?_
  intro i j k hi hj hk ij ik jk L
  apply good i j k hi hj hk ij ik jk
  have cop : (m*n).Coprime (1*s) := by simpa using co
  conv => arg 1; rw [← Nat.mul_one m]
  exact (split cop _ _ _).mpr ⟨L,⟨(pt Y j).2-(pt Y i).2,(pt Y k).2-(pt Y i).2,
    0,1,by simp [Int.ModEq],by simp,by simp [Int.ModEq],by simp⟩⟩

theorem power (hp : p.Prime) (hq : q.Prime) (large : Linear.Range q p)
    (hn : 0<n) (a : ℕ) : Rigid (q^a) p n := by
  have odd := hq.two_le.trans_lt (Linear.smaller hq large)
  have co := Nat.coprime_ordCompl hq hn.ne'
  have step := padding ((co.pow_left a).mul_left (co.pow_left (n.factorization q)))
    (Linear.rigid hq hp large (plane p hp odd).le (overlap hp odd) a (n.factorization q))
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at step

theorem along (em : m=a*b) (ha : 0<a) (h : Rigid b p n)
    (S : Fin m → Finset (XY p)) (Y : Fin m → XY p → ℤ)
    (arc : ∀ i, Arc (S i)) (size : ∀ i, (S i).card = p+1) (good : Good n S Y)
    (i j : Fin m) (same : i.val ≡ j.val [MOD a]) : S i=S j := by
  subst m
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨r,u,rfl⟩ := slots i
  obtain ⟨t,v,rfl⟩ := slots j
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr same
  rw [slot_mod,slot_mod] at eq
  subst t
  exact h _ _ (fun x => arc (slot r x)) (fun x => size (slot r x)) (restrict S Y good r) u v

theorem compose (ha : 0<a) (hb : 0<b) (co : a.Coprime b)
    (left : Rigid a p n) (right : Rigid b p n) : Rigid (a*b) p n := by
  intro S Y arc size good i j
  obtain ⟨k,x,y⟩ := Nat.chineseRemainder co i.val j.val
  let u : Fin (a*b) := ⟨k%(a*b),Nat.mod_lt _ (Nat.mul_pos ha hb)⟩
  have fst : u.val ≡ i.val [MOD a] := by
    change k%(a*b)%a = _
    rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right a b)]
  have snd : u.val ≡ j.val [MOD b] := by
    change k%(a*b)%b = _
    rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
  refine (along rfl ha right S Y arc size good u i fst).symm.trans ?_
  exact along (Nat.mul_comm a b) hb left S Y arc size good u j snd

theorem rigid_all (hp : p.Prime) (hn : 0<n) (hm : 0<m)
    (large : ∀ q ∈ m.primeFactors, Linear.Range q p) : Rigid m p n := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    intro S Y _ _ _ i j
    rw [Subsingleton.elim i j]
  | prime_pow q a hq ha =>
    exact power hp hq (large q (by rw [Nat.primeFactors_prime_pow ha.ne' hq];simp)) hn a
  | coprime a b ha hb co left right =>
    rw [Nat.primeFactors_mul (by omega : a≠0) (by omega : b≠0)] at large
    exact compose (by omega) (by omega) co
      (left (by omega) (fun q hq => large q (Finset.mem_union.mpr (Or.inl hq))))
      (right (by omega) (fun q hq => large q (Finset.mem_union.mpr (Or.inr hq))))

#print axioms rigid_all
end Torus.Ovals
