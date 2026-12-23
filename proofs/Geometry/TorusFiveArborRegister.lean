import TorusFiveArborBlocks
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem registerRow (H:Site 3 4 B z C) (A:Plain z h) (g:1≤B) (P:hits z h i p 2=9):
    registered (token (hits z h i p 3) (roomAt z C h i p 1 1)
      (roomAt z C h i p 1 2)) (layout z C h p 1 i)=true:=by
  have cap:=H.state
  have S:=canPay cap h i p g
  let L (r:K):Fin 4:=⟨roomAt z C h i p 1 r,Nat.lt_succ_iff.mpr (roomAt_le _ _ _ _ _ _ _)⟩
  unfold layout nextType
  rcases (upper_hit z h i p 1).eq_or_lt with E|E
  · obtain ⟨R,T⟩:=gather cap h i p (Nat.zero_le B)
    obtain ⟨a,b,c,F,G,B,_⟩:=T.names
    obtain ⟨r,rfl⟩:=select a (lastLetter H A E F)
    obtain ⟨s,rfl⟩:=select b (lastLetter H A E G)
    obtain ⟨t,rfl⟩:=select c (lastLetter H A E B)
    obtain ⟨u,v,w,J⟩:=as_picture F G B
    change hits z h i p 3=9 at E
    rw [E,J]
    rw [J] at S
    exact whole_case r s t u v w (L 1) (L 2) S
  have B:=blockChild cap H.ok.lip P (.inl E)
  obtain ⟨a,b,c,D⟩:=block_code B (line_size _ _ _ _ _)
  have V:span (arr z h i p 1) 0+span (arr z h i p 1) 1+
      span (arr z h i p 1) 2=hits z h i p 3:=by
    have Q:=census z h i p 1
    rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide] at Q
    rw [col_count,col_count,col_count]
    exact Q
  rw [←V,D]
  rw [D] at S V
  exact partial_case a b c (L 1) (L 2) (V.trans_lt E) S

#print axioms registerRow

end Torus.Pencil.Fuse.Arbor
