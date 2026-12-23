import TorusFiveSheetDrop
namespace Torus.Sheets
open Finset Pencil
variable {p a b n : ℕ} [Fact p.Prime] {f : Fin (2*p^a) → Point}

omit [Fact p.Prime] in
theorem third (h : Cap (p^a) n f) {i j k} (ij : i≠j)
    (xj : xcoord (p^a) (f j)=xcoord (p^a) (f i))
    (xk : xcoord (p^a) (f k)=xcoord (p^a) (f i)) :
    k=i ∨ k=j := by
  by_contra! no
  apply h i j k ij no.1.symm no.2.symm
  have zero {l} (e : xcoord (p^a) (f l)=xcoord (p^a) (f i)) :
      (f l).1-(f i).1 ≡ 0 [ZMOD (p^a:ℕ)] := by
    simpa using ((ZMod.intCast_eq_intCast_iff _ _ _).mp e).sub (Int.ModEq.refl (f i).1)
  exact ⟨(f j).2-(f i).2,(f k).2-(f i).2,0,1,by simpa using zero xj,
    by simp,by simpa using zero xk,by simp⟩

theorem send (ha : 0<a) (h : Cap (p^a) n f) (i j) :
    ∃ k, xcoord (p^a) (f k)=xcoord (p^a) (f i) ∧ digit p (f k)=digit p (f j) := by
  obtain ⟨k,x,y⟩ := Shear.match_row (Tree.prime p) h j (f i).1 ha (by simp)
  refine ⟨k,Eq.symm ?_,Eq.symm ?_⟩
  · rw [xcoord,xcoord,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Nat.cast_pow]
    exact x
  rw [digit,digit,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  simpa using y

theorem unique (ha : 0<a) (h : Cap (p^a) (p^heightIndex p a) f)
    {i j} (x : xcoord (p^a) (f i)=xcoord (p^a) (f j))
    (y : digit p (f i)=digit p (f j)) : i=j := by
  by_contra ne
  have fixed (k) : digit p (f k)=digit p (f i) := by
    obtain ⟨l,xl,yl⟩ := send ha h i k
    rcases third h ne x.symm xl with e|e
    · rw [←yl,e]
    rw [←yl,e,y]
  obtain ⟨u,v,neq⟩ := varies ha h
  exact neq ((fixed u).trans (fixed v).symm)

theorem two (ha : 0<a) (h : Cap (p^a) (p^heightIndex p a) f) :
    (univ.image (fun i => digit p (f i))).card=2 := by
  obtain ⟨i,j,ne⟩ := varies ha h
  obtain ⟨k,xk,yk⟩ := send ha h i j
  have diff : i ≠ k := fun he => ne (by rw [he,yk])
  apply card_eq_two.mpr
  refine ⟨_,_,ne,?_⟩
  ext u
  rw [mem_insert,mem_singleton,mem_image]
  constructor
  · rintro ⟨l,_,rfl⟩
    obtain ⟨w,xw,yw⟩ := send ha h i l
    rcases third h diff xk xw with e|e
    · exact Or.inl (by rw [←yw,e])
    exact Or.inr (by rw [←yw,e,yk])
  rintro (rfl|rfl)
  · exact ⟨_,mem_univ i,rfl⟩
  exact ⟨_,mem_univ j,rfl⟩

#print axioms unique
#print axioms two
end Torus.Sheets
