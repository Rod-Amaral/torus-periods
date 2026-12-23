import TorusFiveChainGridBox
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable (B:Board) {r t s:ℤ} {i j k l u v:I23}

theorem Board.delta (i j:I23) :
    (↑(B.vec j-B.vec i).1.val:ℤ)=(B.x j-B.x i)%16 ∧
    (↑(B.vec j-B.vec i).2.val:ℤ)=(B.y j-B.y i)%16:=by
  change (↑((B.x j:H)-↑(B.x i)).val:ℤ)=_ ∧ (↑((B.y j:H)-↑(B.y i)).val:ℤ)=_
  rw [←Int.cast_sub,←Int.cast_sub,ZMod.val_intCast,ZMod.val_intCast]
  norm_num

theorem Board.near (a:i∈B.part r t) (b:j∈B.part r t)
    (n:3≤(B.part r (2-t)).card) (ne:i≠j) (x:B.x j%4=B.x i%4) :
    closePair (B.vec j-B.vec i):=by
  have E:=B.none_long a b n ne
  have F:=B.delta i j
  unfold closePair
  omega

theorem Board.outer (m:15≤B.size) (n:3≤(B.zone 1 s).card) :
    ∃u v:I23,u∈B.zone 1 s ∧ v∈B.zone 1 s ∧ outerPair (B.vec v-B.vec u):=by
  obtain ⟨u,hu⟩:=card_pos.mp (by omega:0<(B.zone 1 s).card)
  have f:∃v∈B.zone 1 s,B.x v%8≠B.x u%8:=by
    by_contra! h
    let H:I23→Fin 2:=fun j=>⟨((B.x j%16).toNat/8),by omega⟩
    have d:(B.zone 1 s).card≤(univ:Finset (Fin 2)).card:=by
      refine card_le_card_of_injOn H (fun _ _=>mem_univ _) ?_
      intro i hi j hj e
      by_contra ne
      have g:=B.odd_unique m hi hj ne
      have a:=h i hi
      have b:=h j hj
      have c:=congrArg Fin.val e
      dsimp only [H] at c
      omega
    simp at d
    omega
  obtain ⟨v,hv,ne⟩:=f
  have z:=B.odd_unique m hu hv (by rintro rfl;contradiction)
  have U:=(B.zone_mem _ _ _).mp hu
  have V:=(B.zone_mem _ _ _).mp hv
  have T:=B.single (i:=u) (j:=v) (by rintro rfl;contradiction)
    (V.1.trans U.1.symm) 0 (by omega)
  have R:=(B.rules u v).2.2.1
  have P:=B.delta u v
  unfold size at m
  refine ⟨u,v,hu,hv,?_⟩
  unfold outerPair
  omega

theorem Board.nonzero (a:i∈B.part r t) (b:k∈B.part r (2-t)) (h:u∈B.zone 1 s) :
    Sixteen.det (B.vec k-B.vec i) (B.vec u-B.vec i)≠0:=by
  rw [B.part_mem] at a b
  rw [B.zone_mem] at h
  have p:i≠k:=by rintro rfl;omega
  have q:i≠u:=by rintro rfl;omega
  have e:k≠u:=by rintro rfl;omega
  have v:∀b:H,b.val%2=1→∃c:H,c*b=1:=by decide +kernel
  obtain ⟨c,hc⟩:=v (B.vec u-B.vec i).2 (by have:=B.delta i u;omega)
  intro z
  obtain ⟨A,hA⟩:=rays64_of_cap B.pt B.ok
  have D:=A.clean i k u p q e
  rw [hA] at D
  let x:=B.vec k-B.vec i
  let y:=B.vec u-B.vec i
  refine disjoint_left.mp D
    (show y.1*c ∈ rays x from mem_filter.mpr ⟨mem_univ _,?_⟩) (mem_filter.mpr ⟨mem_univ _,?_⟩)
  · change c*y.2=1 at hc
    change x.1*y.2-x.2*y.1=0 at z
    calc
      x.1=x.1*(c*y.2):=by rw [hc,mul_one]
      _=y.1*c*x.2:=by linear_combination c*z
  change y.1 = y.1*c*y.2
  rw [mul_assoc,hc,mul_one]

#print axioms Board.outer
#print axioms Board.nonzero
end

end Torus.Chain
