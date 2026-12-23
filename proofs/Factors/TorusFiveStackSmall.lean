import TorusFiveStackHeights
import TorusFiveResetBound
namespace Torus.Paired
open Finset Stack
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] (B:Board a p) {i j:Idx a p}

omit [Fact p.Prime] in
theorem Board.col0 : B.col 0 i=B.col 0 j ↔ (B.f i).1 ≡ (B.f j).1 [ZMOD W a] := by
  simp only [Board.col,zero_mul,sub_zero,ZMod.intCast_eq_intCast_iff]

theorem Board.copies (odd:2<p) (i:Idx a p) (r:ZMod p) :
    ∃ k, (B.f k).1 ≡ (B.f i).1 [ZMOD W a] ∧ B.Y k=B.Y i ∧ B.X k=r := by
  obtain ⟨F,u,v,_⟩:=B.track odd 0 i
  exact ⟨F r,B.col0.mp ((B.vertical _ _ _).mp (v r)),u.y r,u.x r⟩

theorem Board.diff (odd:2<p) (x:(B.f i).1 ≡ (B.f j).1 [ZMOD W a]) (e:B.Y i≠B.Y j) :
    ¬ (B.f i).2 ≡ (B.f j).2 [ZMOD H a] := by
  intro y
  let t:=(B.X i-B.X j)/(B.Y i-B.Y j)
  have he : B.proj t i=B.proj t j := by
    have g:t*(B.Y i-B.Y j)=B.X i-B.X j:=div_mul_cancel₀ _ (sub_ne_zero.mpr e)
    unfold Board.proj
    linear_combination -g
  let S:=B.slice t (B.proj t j)
  have small : S⊆{i,j} := by
    intro k hk
    by_contra no
    simp only [mem_insert,mem_singleton,not_or] at no
    apply B.avoid odd (fun h => e (by rw [h])) (Ne.symm no.1) (Ne.symm no.2) _
      (B.right (B.mem.mpr he) (B.mem.mpr rfl) hk)
    refine ⟨0,1,(B.f k).1-(B.f i).1,(B.f k).2-(B.f i).2,?_,?_,by simp,by simp⟩
    · simpa using x.symm.sub_right (B.f i).1
    simpa using y.symm.sub_right (B.f i).2
  have bd:=(card_le_card small).trans card_le_two
  rw [show S=B.slice t (B.proj t j) from rfl,B.sectionSize odd,W,pow_succ] at bd
  have := Nat.two_pow_pos a
  omega

theorem small_stable (B:Board 0 p) (odd:2<p) {i j:Idx 0 p}
    (x:(B.f i).1 ≡ (B.f j).1 [ZMOD W 0]) (e:B.Y i=B.Y j) :
    (B.f i).2 ≡ (B.f j).2 [ZMOD H 0] := by
  have some : ∃ k∈B.on (B.f i) (0,1), B.Y k≠B.Y i := by
    obtain ⟨k,hk,l,hl,ne⟩:=B.vertical_mix odd 0 i
    by_cases g : B.Y k=B.Y i
    · exact ⟨l,hl,fun h => ne (g.trans h.symm)⟩
    exact ⟨k,hk,g⟩
  obtain ⟨k,hk,d⟩:=some
  have g:=B.col0.mp ((B.vertical _ _ _).mp hk)
  have m:=B.diff odd g d
  have n:=B.diff odd (g.trans x) (fun h=>d (h.trans e.symm))
  simp only [H,Int.ModEq] at m n ⊢
  norm_num at m n ⊢
  omega

#print axioms small_stable
end Torus.Paired
