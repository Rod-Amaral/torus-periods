import TorusFiveBinaryMeet
import TorusFiveSixFinal

/-! A transversal of each row parity at the first full binary height. -/
namespace Torus.Shear
abbrev Parity := ZMod 2
variable {a : ℕ} {f : Ix 2 (a+1) → Point}

theorem parities (h : First f) (s : Parity) : ∃ i, ((f i).2 : Parity) = s := by
  by_contra! ne
  have all (i j) : (f i).2 ≡ (f j).2 [ZMOD (2:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    exact (by decide : ∀ a b t : Parity, a ≠ t → b ≠ t → a = b) _ _ s (ne i) (ne j)
  let g (i) : Point := ((f i).1,(f i).2/2)
  have fsmall : HasCap (2^(a+1)) (2^(a+a)) (2*2^(a+1)) := by
    refine ⟨g,?_⟩
    intro i j k ij ik jk line
    apply h i j k ij ik jk
    obtain ⟨b,c,t,u,ax,ay,bx,by'⟩ := line
    have move {v : Ix 2 (a+1)} {r : ℤ} (he : (g v).2 - (g i).2 ≡ r*u [ZMOD (2^(a+a):ℕ)]) :
        (f v).2-(f i).2 ≡ r*(2*u) [ZMOD (2^(a+1+a):ℕ)] := by
      have eq : (f v).2-(f i).2 = 2*((f v).2/2-(f i).2/2) := by
        have d := Int.emod_add_mul_ediv (f v).2 2
        rw [show (f v).2%2 = (f i).2%2 from all v i] at d
        linear_combination Int.emod_add_mul_ediv (f i).2 2 - d
      rw [eq,mul_left_comm,show a+1+a=a+a+1 by omega,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
      exact he.mul_left' (c:=2)
    exact ⟨b,c,t,2*u,ax,move ay,bx,move by'⟩
  have full : tau (2^(a+1)) (2^(a+a)) = 2*2^(a+1) :=
    le_antisymm (tau_bound _ _) (le_tau (by positivity) fsmall)
  have bound := full_lower (a:=a+1) (b:=a+a) Nat.prime_two (by omega) full
  simp only [floorExp,ite_true] at bound
  omega

theorem prescribed (h : First f) (s : Parity) (x : ℤ) :
    ∃ i, ((f i).2 : Parity)=s ∧ (2:ℤ)^(a+1) ∣ (f i).1-x := by
  obtain ⟨u,hu⟩ := parities h s
  obtain ⟨i,dx,dy⟩ := match_row (a:=a+1) Nat.prime_two h u x (j:=0) (by omega) (by simp)
  have e : (f u).2 ≡ (f i).2 [ZMOD (2:ℕ)] := Int.modEq_iff_dvd.mpr dy
  exact ⟨i,((ZMod.intCast_eq_intCast_iff ..).mpr e).symm.trans hu,dx⟩

theorem hit_target (h : First f) (P : Point) :
    ∃ i j, i ≠ j ∧ ((f i).2:Parity)=P.2 ∧ ((f j).2:Parity)=P.2 ∧
      Line (2^(a+1)) (2^(a+1+a)) (f i) (f j) P := by
  obtain ⟨i,e,d⟩ := prescribed h (P.2:Parity) (P.1+1)
  have dx : (2:ℤ) ∣ (f i).1 - (P.1+1) := (dvd_pow_self _ (Nat.succ_ne_zero a)).trans d
  have dy := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp e)
  obtain ⟨j,ij,hj,line⟩ := across h i P (by omega) dy
  have eq : (f i).2 ≡ (f j).2 [ZMOD (2:ℕ)] := Int.modEq_iff_dvd.mpr hj
  exact ⟨i,j,ij,e,((ZMod.intCast_eq_intCast_iff ..).mpr eq).symm.trans e,line⟩

#print axioms hit_target
end Torus.Shear
