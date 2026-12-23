import TorusFiveStackSmall
namespace Torus.Paired
open Finset Stack
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] (B:Board a p) {i j:Idx a p}


theorem Board.constant_y (big:19≤p) (pos:0<a) (e:B.Y i=B.Y j) :
    (B.f i).2 ≡ (B.f j).2 [ZMOD H a] := by
  have beam:Beam a a 0:=⟨pos,le_rfl,Or.inr rfl⟩
  obtain ⟨D,s,r⟩:=beam.exists
  have d:=(B.stages big (B.Y i) (k:=a) le_rfl) a pos le_rfl 0 beam D s r i rfl
  obtain ⟨F,u,v,_⟩:=B.dense_track (by omega) s d
  have same:F (B.X j)=j:=card_le_one.mp (B.uniform_cross pos big (B.Y i) (B.X j)) _
    (B.in_cross.mpr ⟨u.x _,u.y _⟩) _ (B.in_cross.mpr ⟨rfl,e.symm⟩)
  have g:=v (B.X j)
  rw [same] at g
  simpa only [stripe,mul_zero,zero_mul,sub_zero,Agree,H,Nat.cast_pow,Nat.cast_ofNat]
    using (r.on _ _ _).mp g

theorem Board.rule (big:19≤p) : Rule (W a) (H a) p B.f := by
  have odd:2<p:=by omega
  constructor
  · exact B.copies odd
  · intro i j x e
    refine ⟨x,?_⟩
    by_cases h:0<a
    · exact B.constant_y big h e
    obtain rfl : a=0 := by omega
    exact small_stable B odd x e
  intro i j x e r
  by_contra n
  exact B.separate odd n r e 0 (B.col0.mpr x)

theorem binary_rigid (big:19≤p) : Rigid (W a) (H a) p := by
  intro I _ f h
  let e := (Fintype.equivFinOfCardEq h.1).symm
  let B : Board a p:=⟨f ∘ e,fun _ _ _ ij ik jk=>h.2 _ _ _
    (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)⟩
  have s:=B.rule big
  constructor
  · intro i r
    obtain ⟨t,rfl⟩:=e.surjective i
    obtain ⟨k,x,z,y⟩:=s.copy t r
    exact ⟨e k,x,z,y⟩
  · intro i j x z
    obtain ⟨v,rfl⟩:=e.surjective i
    obtain ⟨w,rfl⟩:=e.surjective j
    exact s.stable v w x z
  intro i j x z y
  obtain ⟨v,rfl⟩:=e.surjective i
  obtain ⟨w,rfl⟩:=e.surjective j
  exact congrArg e (s.unique v w x z y)

#print axioms binary_rigid
end Torus.Paired
