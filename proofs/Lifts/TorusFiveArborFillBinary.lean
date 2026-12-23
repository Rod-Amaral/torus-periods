import TorusFiveArborFillStrip
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem compare_hits {l b:ℤ} (T:t≡l [ZMOD m]) (B:Pass m t c P) (G:Pass m l b P) :
    pick m (fun y=>t*y+c) f V=pick m (fun y=>l*y+b) f V:=by
  have E:c≡b [ZMOD m]:=by
    have H:=(Int.ModEq.trans (Int.ModEq.symm B) G).sub (T.mul_right P.2)
    simpa only [add_sub_cancel_left] using H
  ext i
  rw [pick,pick,mem_filter,mem_filter]
  have K:=(T.mul_right (f i).2).add E
  exact and_congr_right (fun _=>⟨fun L=>L.trans K,fun L=>L.trans K.symm⟩)

theorem binary (k d:ℕ) : Works 2 k d :=by
  intro α f V _ H
  obtain ⟨x,X⟩:=missing (f:=f) (by decide:0<2) H 0
  obtain ⟨y,Y⟩:=missing (f:=f) (by decide:0<2) H 1
  refine ⟨(x,x-y),?_⟩
  intro t c B
  have T:t≡0 [ZMOD ↑(2:ℕ)] ∨ t≡1 [ZMOD ↑(2:ℕ)]:=by
    simp only [Int.ModEq];norm_num;omega
  rcases T with U|U
  · rw [compare_hits U B (b:=x) (by simp [Pass])]
    exact X
  rw [compare_hits U B (b:=y) (by simp [Pass])]
  exact Y

def six : Fin 6→Point := ![(0,0),(1,0),(2,0),(0,1),(2,1),(1,2)]

theorem six_ok : Bound 4 2 six univ :=by
  have E:∀s b:Fin 4,(pick 4 (fun v=>(s.val:ℤ)*v+b.val) six univ).card≤2:=by
    decide +kernel
  intro t c
  let s:Fin 4:=⟨(t%4).toNat,by omega⟩
  let b:Fin 4:=⟨(c%4).toNat,by omega⟩
  have T:t≡s.val [ZMOD ↑(4:ℕ)]:=by simp only [s,Int.ModEq];norm_num;omega
  have G:c≡b.val [ZMOD ↑(4:ℕ)]:=by simp only [b,Int.ModEq];norm_num;omega
  apply le_trans _ (E s b)
  apply card_le_card
  intro i I
  obtain ⟨H,A⟩:=mem_filter.mp I
  exact mem_filter.mpr ⟨H,Int.ModEq.trans A ((T.mul_right _).add G)⟩

theorem four : ¬Works 4 2 2:=by
  intro A
  have L:Local 4 (fun v=>1-v*v):=by
    intro m _ x y Q
    exact (Int.ModEq.refl _).sub (Q.mul Q)
  have D:Abundant 4 2 2 six univ:=⟨six_ok,by rw [card_univ,Fintype.card_fin]⟩
  exact (by decide +kernel : ¬(pick 4 (fun v=>1-v*v) six univ).card≤2)
    (A.non_linear (by decide) D L)

end Torus.Projection.Energy.Fill
