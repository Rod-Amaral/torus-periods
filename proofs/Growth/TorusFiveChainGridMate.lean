import TorusFiveChainGridNear
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {r t s:ℤ} {i j k l u v:I23}

theorem Quad.solid (g:Quad B r t)
    (h:∀j∈B.part r t,B.x j%4=B.x i%4) :
    ∃j∈B.part r t, i≠j ∧ B.x j%8=B.x i%8:=by
  let code (j:I23) := (B.x j%16).toNat
  let target:=(range 16).filter (fun x:ℕ=>(x:ℤ)%4=B.x i%4)
  have size:target.card=4:=by
    have D:∀q:Fin 4,((range 16).filter (fun x:ℕ=>(x:ℤ)%4=q.val)).card=4:=by decide +kernel
    convert D ⟨(B.x i%4).toNat,by omega⟩ using 1
    unfold target
    rw [Int.toNat_of_nonneg (show 0≤B.x i%4 by omega)]
  have eq:(B.part r t).image code=target:=by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro m hm
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hm
      have:=h j hj
      simp only [code,target,mem_filter,mem_range]
      omega
    rw [card_image_of_injOn,size,g.four]
    intro j hj l hl e
    by_contra n
    have E:=B.none_long hj hl g.neighbors n
    unfold code at e;omega
  have p:((B.x i+8)%16).toNat∈target:=by
    simp only [target,mem_filter,mem_range];omega
  rw [←eq] at p
  obtain ⟨j,hj,z⟩:=mem_image.mp p
  unfold code at z
  exact ⟨j,hj,by rintro rfl;omega,by omega⟩

theorem Quad.mate (g:Quad B r t) (a:i∈B.part r t) :
    ∃j∈B.part r t, i≠j ∧ B.x j%8=B.x i%8 ∧ B.y j%16=B.y i%16:=by
  have E:∃j∈B.part r t, i≠j ∧ B.x j%8=B.x i%8:=by
    rcases g.centered a with one|⟨j,k,l,b,ij,xj,c,d,kl,xl,n⟩
    · exact g.solid one
    obtain ⟨u,v,hu,hv,uv⟩:=B.outer g.big n
    have x:=B.near a b g.neighbors ij xj
    have y:=B.near c d (by rw [show 2-(2-t)=t by omega,g.four];decide) kl xl
    have ai:=(B.part_mem _ _ _).mp a
    have ck:=(B.part_mem _ _ _).mp c
    have ou:=(B.zone_mem _ _ _).mp hu
    have wk:=B.delta i k
    have zu:=B.delta i u
    have wx:(B.vec k-B.vec i).1.val%4=2*((B.vec u-B.vec i).1.val%2):=by
      split_ifs at ou <;> omega
    have wy:(B.vec k-B.vec i).2.val%4=2:=by omega
    have zy:(B.vec u-B.vec i).2.val%2=1:=by omega
    refine ⟨j,b,ij,?_⟩
    have F:(B.vec j-B.vec i).1.val%8=0:=by
      apply box x y uv wx wy zy
      intro A hA C hC T hT
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hA hC hT
      have I:∃z∈B.part r t,A=B.vec z-B.vec i:=by
        rcases hA with rfl|e
        · exact ⟨i,a,(sub_self _).symm⟩
        exact ⟨j,b,e⟩
      have K:∃z∈B.part r (2-t),C=B.vec z-B.vec k:=by
        rcases hC with rfl|e
        · exact ⟨k,c,(sub_self _).symm⟩
        exact ⟨l,d,e⟩
      have U:∃z∈B.zone 1 (if B.x i%4=B.x k%4 then r else 1-r),T=B.vec z-B.vec u:=by
        rcases hT with rfl|e
        · exact ⟨u,hu,(sub_self _).symm⟩
        exact ⟨v,hv,e⟩
      obtain ⟨p,hp,rfl⟩:=I
      obtain ⟨q,hq,rfl⟩:=K
      obtain ⟨z,hz,rfl⟩:=U
      rw [show B.vec k-B.vec i+(B.vec q-B.vec k)-(B.vec p-B.vec i)=B.vec q-B.vec p by abel,
        show B.vec u-B.vec i+(B.vec z-B.vec u)-(B.vec p-B.vec i)=B.vec z-B.vec p by abel]
      exact B.nonzero hp hq hz
    have:=B.delta i j
    omega
  obtain ⟨j,hj,ne,xj⟩:=E
  exact ⟨j,hj,ne,xj,((B.none_long a hj g.neighbors ne).2.2 xj.symm).symm⟩

#print axioms Quad.mate
end

end Torus.Chain
