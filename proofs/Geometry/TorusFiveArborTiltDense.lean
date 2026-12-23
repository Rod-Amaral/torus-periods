import TorusFiveArborTiltPlanar
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

theorem splitDense (hp:p.Prime) (H:Bound (p^a) f V)
    (big:2*p^a+2≤V.card+p):Split p a f V:=by
  let _:NeZero p:=⟨hp.ne_zero⟩
  induction a generalizing f V with
  | zero=>exact smallSplit (by simpa using H.size (Nat.pow_pos hp.pos))
  | succ a ih=>
    by_cases Q:Constant p f V
    case neg=>
      unfold Constant at Q
      push Not at Q
      obtain ⟨i,hi,j,hj,ne⟩:=Q
      exact separate hp (Nat.succ_pos a) H big hi hj ne
    have B:∀u:ZMod p,Split p a (reduce p f) (block p f V u):=by
      intro u
      have X:=H.denseLane hp Q u
      exact ih (H.lane Q u) (by omega)
    unfold Split at B
    choose g G using B
    refine ⟨fun i=>g (lane p f i) i,?_⟩
    intro i hi j hj ne eq
    by_cases x:lane p f i=lane p f j
    · dsimp only at eq
      rw [←x] at eq
      exact rise hp x (Q i hi j hj)
        (G _ _ (mem_filter.mpr ⟨hi,rfl⟩) _ (mem_filter.mpr ⟨hj,x.symm⟩) ne eq)
    have D:¬(p:ℤ) ∣ (f j).1-(f i).1:=by
      rwa [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    refine ⟨fun h=>D ((dvd_pow_self _ (Nat.succ_ne_zero a)).trans h),?_⟩
    intro d _ hd
    by_cases l:d=0
    · rw [l,pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      exact Q i hi j hj
    exact (D ((dvd_pow_self _ l).trans hd)).elim

theorem evenDensePower (hp:p.Prime) (ha:0<a)
    (big:2*p^a+2≤tau (p^a) (p^b)+p):Even (tau (p^a) (p^b)):=by
  have hm:=Nat.pow_pos hp.pos (n:=a)
  have hn:=Nat.pow_pos hp.pos (n:=b)
  have ab:a≤b:=by
    by_contra! h
    have X:=Nat.pow_le_pow_right hp.pos (show b+1≤a by omega)
    rw [pow_succ'] at X
    have P:p≤p^a:=Nat.le_self_pow ha.ne' p
    have Y:=swapBound hm hn
    have R:=Nat.mul_le_mul_right (p^b) hp.two_le
    omega
  obtain ⟨f,H⟩:=tau_spec hm hn
  obtain ⟨k,X,Y⟩:=(splitDense hp (fromCap hm H) (by simpa using big)).doubleBound hp ha ab H
  rw [Fintype.card_fin] at X
  exact ⟨k,by omega⟩

theorem evenDense (hp:p.Prime) (ha:0<a) (hn:0<n)
    (small:2*p^a-tau (p^a) n<p):Even (tau (p^a) n):=by
  by_cases h:p=2
  · have K:=powerGap hp ha hn
    rw [K.2.mpr (K.1.mp (by omega))]
    exact ⟨p^a,by omega⟩
  by_cases odd:2*p^a-tau (p^a) n=p-1
  · have K:=hp.odd_of_ne_two h
    obtain ⟨l,L⟩:=K
    have:=tau_bound (p^a) n
    refine ⟨p^a-l,by omega⟩
  rw [primaryOnly hp a hn] at small odd ⊢
  exact evenDensePower hp ha (by omega)

theorem evenMaximum {t:ℕ} (hp:p.Prime) (ha:0<a) (hn:0<n)
    (maximum:IsGreatest {k | HasSet (p^a) n k} t)
    (small:2*p^a-t<p):Even t:=by
  have E:=maximum.unique (tau_isGreatest (Nat.one_lt_pow ha.ne' hp.one_lt) hn)
  subst t
  exact evenDense hp ha hn small

#print axioms splitDense
#print axioms evenDense
#print axioms evenMaximum

end Near

end Torus.Projection
