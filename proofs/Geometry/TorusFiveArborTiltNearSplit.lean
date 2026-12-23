import TorusFiveArborTiltLane
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

theorem Bound.denseLane (hp:p.Prime) [NeZero p] (H:Bound (p^(a+1)) f V)
    (Q:Constant p f V) (u:ZMod p):
    V.card+2*p^a≤(block p f V u).card+2*p^(a+1):=by
  have E:(∑w:ZMod p,(block p f V w).card)=V.card:=by
    unfold block
    rw [sum_card_fiberwise_eq_card_filter V univ (Near.lane p f)]
    simp
  rw [←sum_erase_add _ _ (mem_univ u)] at E
  have C:=sum_le_card_nsmul ((univ:Finset (ZMod p)).erase u)
    (fun w=>(block p f V w).card) (2*p^a)
    (fun w _=>(H.lane Q w).size (Nat.pow_pos hp.pos))
  rw [smul_eq_mul] at C
  have D:((univ:Finset (ZMod p)).erase u).card+1=p:=by
    rw [card_erase_add_one (mem_univ u),card_univ,ZMod.card]
  have L:=congrArg (· *(2*p^a)) D
  rw [add_mul,one_mul,mul_left_comm p 2,←pow_succ'] at L
  omega

theorem smallSplit (H:V.card≤2):Split p a f V:=by
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le
    (show Fintype.card V≤Fintype.card Bool by simpa using H)
  refine ⟨fun i=>if hi:i∈V then e ⟨i,hi⟩ else false,?_⟩
  intro i hi j hj ne eq
  simp only [dite_eq_left hi,dite_eq_left hj] at eq
  exact (ne (congrArg Subtype.val (e.injective eq))).elim

/-- All but fewer than half a prime's worth of vacancies. -/
theorem splitNear (hp:p.Prime) (H:Bound (p^a) f V)
    (big:4*p^a<2*V.card+p):Split p a f V:=by
  let _:NeZero p:=⟨hp.ne_zero⟩
  induction a generalizing f V with
  | zero=>exact smallSplit (by simpa using H.size (Nat.pow_pos hp.pos))
  | succ a ih=>
    by_cases Q:Constant p f V
    case neg=>
      unfold Constant at Q
      push Not at Q
      obtain ⟨i,hi,j,hj,ne⟩:=Q
      have L:p≤p^(a+1):=Nat.le_self_pow (Nat.succ_ne_zero a) p
      exact mixedSplit hp (Nat.succ_pos a) H (by omega) (by omega) hi hj ne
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

#print axioms splitNear

end Near

end Torus.Projection
