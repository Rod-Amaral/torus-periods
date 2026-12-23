import TorusFiveArborRealRestrict
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}


variable {g:κ→Point} {U:Finset κ} {A B:Point}

theorem slice_supply (M:Restores r d) (co:m.Coprime r) (hn:0<n)
    (H:Cap (m*r) n f) (S:Slice m f V) (J:r*2≤V.card+d):FullCount r 2 f V:=by
  obtain ⟨κ,g,U,W,T⟩:=M _ _ n hn (on_slice co hn H S) univ
    (by simpa only [card_univ,Fintype.card_coe,mul_comm 2] using J)
  refine ⟨κ,g,U,by simpa only [card_univ,Fintype.card_coe] using W,?_⟩
  intro t c
  rw [←T t c]
  congr 1
  simp only [pick,card_filter]
  rw [←sum_attach]
  rfl

theorem across (hm:0<m) (hr:0<r) (co:m.Coprime r) (M:Restores r d) (hn:0<n)
    (H:Cap (m*r) n f) (J:2*(m*r)≤V.card+d):Across m r 2 f V:=by
  have K:Abundant (m*r) 2 d f V:=⟨cap_bound (Nat.mul_pos hm hr) H,by rwa [mul_comm _ 2]⟩
  intro t c
  exact slice_supply M co hn H ⟨t,c,fun _ T=>(mem_filter.mp T).2⟩ (K.reduce hm hr co t c).2

theorem Restores.product (hm:0<m) (hr:0<r) (co:m.Coprime r) (D:Room r d)
    (M:Restores m d) (R:Restores r d):Restores (m*r) d:=by
  intro α f n hn H V J
  apply join hm hr co D (by rwa [mul_comm _ 2]) (across hm hr co R hn H J)
  rw [mul_comm m] at H J
  exact across hr hm co.symm M hn H J

theorem Across.reduce (hm:0<m) (hn:0<n) (A:Across m n k f V) (J:m*n*k≤V.card+d)
    {u:ℤ→ℤ} (L:Local n u):Abundant m k d f (pick n u f V):=by
  have B (v:ℤ→ℤ) (C:Local n v):Bound m k f (pick n v f V):=by
    intro t c
    rw [pick_comm]
    exact (A t c).safe hn C
  refine ⟨B u L,lower_bound hn _ (by rw [←mul_assoc,mul_comm n];exact J) ?_⟩
  intro c
  exact bound_sum hm (B _ (fun j D x y U=>(L j D x y U).add_right c))

theorem secure_mixed (hm:0<m) (hr:0<r) (co:m.Coprime r) (D:Two m d)
    (R:Restores r d):Secure (m*r) d:=by
  intro α f n hn H V J u L
  have A:=(across hm hr co R hn H J).reduce hm hr (d:=d)
    (by rwa [mul_comm _ 2]) (L.restrict (dvd_mul_left r m))
  rw [pick_mul (u:=u) (v:=u) co (fun _=>.refl _) (fun _=>.refl _),pick_comm]
  exact (D.works hm).non_linear hm A (L.restrict (dvd_mul_right m r))

end Genuine

end Torus.Projection.Energy.Fill
