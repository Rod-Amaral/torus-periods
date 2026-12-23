import TorusFiveTwinGridOrder
namespace Torus.Weave
open Torus.Sixteen Finset

theorem Sample.no19 (V:Sample) : False:=by
  obtain ⟨D,p⟩:=rays_of_cap V.point V.cap
  obtain ⟨A,L,h⟩:=V.make_long p
  have E:∃c d:F, c≠d ∧ 10≤V.len c ∧ V.len d=19-V.len c:=by
    have H:=V.sum
    by_cases q:10≤V.len 0
    · exact ⟨0,1,by decide,q,by omega⟩
    exact ⟨1,0,by decide,by omega,by omega⟩
  obtain ⟨c,d,ne,big,tot⟩:=E
  obtain ⟨B,hB,⟨M⟩⟩:=V.matching p h c
  obtain ⟨C,hC,⟨N⟩⟩:=V.matching p h d
  obtain ⟨x,hx⟩:=M.largest
  obtain ⟨y,hy⟩:=N.largest
  have lo:=V.min d
  have l:A.n (x,c)≤8:=long_le L (u:=(x,c)) (v:=(y,d)) ne (by omega)
  have r:A.n (y,d)≤8:=long_le L (u:=(y,d)) (v:=(x,c)) ne.symm (by omega)
  apply clash (u:=(x,c)) (v:=(y,d)) big (V.max c) L ne
  · intro a b ax;exact M.steps x hB (V.min c) ax hx l
  intro a b ax;rw [←tot];exact N.steps y hC lo ax hy r

theorem upper32 : tau 16 32≤18:=by
  by_contra! h
  obtain ⟨f,cap⟩:=tau_spec (by decide:0<16) (by decide:0<32)
  let e:J→Fin (tau 16 32):=Fin.castLE h
  have inj:Function.Injective e:=fun _ _ g=>Fin.ext (congrArg (fun i:Fin (tau 16 32)=>i.val) g)
  exact Sample.no19 ⟨fun i=>f (e i),fun _ _ _ a b c=>cap _ _ _ (inj.ne a) (inj.ne b) (inj.ne c)⟩

theorem sizes : tau 16 32=18 ∧ tau 48 864=54:=by
  have u:tau 48 864≤3*tau 16 32:=amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<2^5) (by decide) 1 3
  have a:=upper32
  have b:=Sixteen.candidates.1
  omega

theorem one_left : exactFormula 48=6912 ↔ tau 48 1728=3*tau 16 64:=by
  rw [Sixteen.two_left,sizes.1,sizes.2,and_iff_right (by decide)]

#print axioms upper32
#print axioms sizes
#print axioms one_left

end Torus.Weave
