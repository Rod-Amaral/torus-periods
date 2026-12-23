import TorusFiveBinaryCompress

/-! Translate and shear the candidate transversal at width sixteen. -/
namespace Torus.BinaryThree.Test16

def point (f : ℕ → ℕ) (i : ℕ) : Point := (↑i,↑(f i))
structure Shape (f : ℕ → ℕ) : Prop where
  size : ∀ i, f i<32
  zero : f 0=0
  one : f 1<2
  four : ∀ i j, i%4=j%4 → f i%2=f j%2
  eight : ∀ i j, i%8=j%8 → f i%4=f j%4
  safe : ∀ i j k, i<16 → j<16 → k<16 → i≠j → i≠k → j≠k →
    ¬Line 16 32 (point f i) (point f j) (point f k)

theorem normalized (h : Transversal 3) : ∃ f, Shape f := by
  obtain ⟨g,c,x,close⟩ := h
  let G (i : ℕ) := g (i:H 3)
  let t := ((G 1).2-(G 0).2)/2
  let w (i : ℕ) := (G i).2-(G 0).2-2*t*i
  let f (i : ℕ) := (w i%32).toNat
  have sm (i) : f i<32 := by unfold f;omega
  have xg (i : ℕ) : (G i).1 ≡ i [ZMOD (16:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact x (i:H 3)
  have xf (i j : ℕ) : (G i).1-(G j).1 ≡ (i:ℤ)-j [ZMOD (16:ℕ)] :=
    (xg i).sub (xg j)
  have yg (i) : w i ≡ f i [ZMOD (32:ℕ)] := by
    unfold Int.ModEq f
    norm_num
    omega
  have last (i j : ℕ) : (G i).2-(G j).2 ≡ (f i:ℤ)-f j+2*t*((i:ℤ)-j) [ZMOD (32:ℕ)] := by
    have e := ((yg i).sub (yg j)).add_right (2*t*((i:ℤ)-j))
    rwa [show w i-w j+2*t*((i:ℤ)-j)=(G i).2-(G j).2 by unfold w;ring] at e
  have dist {i j : ℕ} (hi : i<16) (hj : j<16) (ne : i≠j) : (i:H 3)≠(j:H 3) := by
    intro e
    have t1 := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at t1
    exact ne t1
  refine ⟨f,sm,?_,?_,?_,?_,?_⟩
  · simp [f,w]
  · have ew : w 1=((G 1).2-(G 0).2)%2 := by simp only [w,t,Nat.cast_one,mul_one];omega
    unfold f
    rw [ew]
    omega
  · intro i j e
    have dx := xf i j
    rw [Int.modEq_iff_dvd] at dx
    norm_num at dx
    have dy : (4:ℤ) ∣ 2*((G i).2-(G j).2) := close (i:H 3) (j:H 3) 2 (by decide)
      (by change (4:ℤ) ∣ (G i).1-(G j).1;omega)
    have v := last i j
    rw [Int.modEq_iff_dvd] at v
    norm_num at v
    have even : (2:ℤ) ∣ 2*t*((i:ℤ)-j) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    omega
  · intro i j e
    have dx := xf i j
    rw [Int.modEq_iff_dvd] at dx
    norm_num at dx
    have dy : (8:ℤ) ∣ 2*((G i).2-(G j).2) := close (i:H 3) (j:H 3) 3 (by decide)
      (by change (8:ℤ) ∣ (G i).1-(G j).1;omega)
    have v := last i j
    rw [Int.modEq_iff_dvd] at v
    norm_num at v
    have even : (4:ℤ) ∣ 2*t*((i:ℤ)-j) := dvd_mul_of_dvd_right (by omega) _
    omega
  intro i j k hi hj hk ij ik jk lin
  apply c (i:H 3) (j:H 3) (k:H 3) (dist hi hj ij) (dist hi hk ik) (dist hj hk jk)
  obtain ⟨a,b,u,v,ax,ay,bx,by'⟩ := lin
  have move {r : ℕ} {l : ℤ} (e : (r:ℤ)-i ≡ l*u [ZMOD (16:ℕ)])
      (p : (f r:ℤ)-f i ≡ l*v [ZMOD (32:ℕ)]) :
      (G r).2-(G i).2 ≡ l*(v+2*t*u) [ZMOD (32:ℕ)] := by
    have k : 2*((r:ℤ)-i) ≡ 2*(l*u) [ZMOD (32:ℕ)] := e.mul_left' (c:=2)
    apply (last r i).trans
    convert p.add (k.mul_left t) using 1 <;> ring
  exact ⟨a,b,u,v+2*t*u,(xf j i).trans ax,move ax ay,(xf k i).trans bx,move bx by'⟩

#print axioms normalized
end Torus.BinaryThree.Test16
