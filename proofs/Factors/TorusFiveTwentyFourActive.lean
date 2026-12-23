import TorusFiveTwentyFourGraphs
namespace Torus.TwentyFour
variable {B : Board} {r : K} {s : Par}

theorem Good.mirror {g : H → H} (h : Good g) : Good (fun x => g (1-x)) := by
  refine ⟨by simpa using h.one,by simpa using h.zero,?_,?_⟩
  · intro x
    rw [show (1:H)-(x+4)=1-x+4 by revert x;decide]
    exact h.share _
  intro i j k ij ik jk t
  have inj : Function.Injective (fun x : H => 1-x) := fun _ _ he => sub_right_inj.mp he
  have d := h.clear (1-i) (1-j) (1-k) (inj.ne ij) (inj.ne ik) (inj.ne jk) (-t)
  constructor
  · intro a b
    apply d.1
    · linear_combination a
    linear_combination b
  intro a b
  apply d.2
  · linear_combination -a
  linear_combination -b

theorem Graph.avoid (A : Graph B r s) (flat : ∀ i j, low (A.Y i) = low (A.Y j))
    {i j k : H} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u v a b : H) (ja : j-i=a*u) (jb : A.W j-A.W i=a*v)
    (ka : k-i=b*u) (kb : A.W k-A.W i=b*v) : False := by
  apply B.avoid (A.inj.ne ij) (A.inj.ne ik) (A.inj.ne jk) _
    (B.vertical3 ((A.row j).trans (A.row i).symm) ((A.row k).trans (A.row i).symm))
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective v
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective b
  have xx (x : H) (t : ℤ) (e : x-i=(t:H)*m) :
      (B.f (A.idx x)).1-(B.f (A.idx i)).1 ≡ t*m [ZMOD (8:ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul]
    change B.X (A.idx x)-B.X (A.idx i)=_
    rwa [A.hor,A.hor]
  have yy (x : H) (t : ℤ) (e : A.W x-A.W i=(t:H)*n) :
      (B.f (A.idx x)).2-(B.f (A.idx i)).2 ≡ t*(4*n) [ZMOD (32:ℕ)] := by
    have d1 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp ((A.par x).trans (A.par i).symm)
    have h := flat x i
    simp only [Graph.Y,Board.Y,map_intCast] at h
    have d2 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp h
    have eq : (B.f (A.idx x)).2-(B.f (A.idx i)).2 =
        4*((B.f (A.idx x)).2/4-(B.f (A.idx i)).2/4) := by
      unfold Int.ModEq at d1 d2
      norm_num at d1 d2
      omega
    have mv : (B.f (A.idx x)).2/4-(B.f (A.idx i)).2/4 ≡ t*n [ZMOD (8:ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul]
      exact e
    rw [eq,mul_left_comm]
    exact mv.mul_left' (c:=4)
  exact ⟨c,d,m,4*n,xx j c ja,yy j c jb,xx k d ka,yy k d kb⟩

theorem Graph.not_flat (A : Graph B r s) : ¬ ∀ i j, low (A.Y i) = low (A.Y j) := by
  intro flat
  let t := A.W 1-A.W 0
  let f (x : H) := A.W x-A.W 0-t*x
  have good : Good f := by
    refine ⟨by simp [f],by simp [f,t],?_,?_⟩
    · intro x
      have m : (4:H)*4=0 := by decide
      unfold f
      linear_combination A.shared x - t*m
    intro i j k ij ik jk c
    constructor
    · intro a b
      unfold f at a b
      exact A.avoid flat ij ik jk 1 (c+t) (j-i) (k-i) (by ring)
        (by linear_combination a) (by ring) (by linear_combination b)
    intro a b
    unfold f at a b
    apply A.avoid flat ij ik jk c (1+t*c) (f j-f i) (f k-f i)
    · unfold f; linear_combination a
    · unfold f; linear_combination t*a
    · unfold f; linear_combination b
    unfold f; linear_combination t*b
  exact no_flat good good.mirror

def Graph.tag (A : Graph B r s) := low (A.Y 0)

theorem Graph.parity (A : Graph B r s) (x : H) : low (A.Y x) = low x + A.tag := by
  have cases (y : H) : low y = low 0 ∨ low y = low 1 :=
    (by decide : ∀ u : Par, u=low 0 ∨ u=low 1) _
  have ne : low (A.Y 0) ≠ low (A.Y 1) := by
    intro eq
    have u (y : H) : low (A.Y y) = low (A.Y 0) :=
      (cases y).elim (fun h => A.same h) (fun h => (A.same h).trans eq.symm)
    exact A.not_flat (fun i j => (u i).trans (u j).symm)
  rcases cases x with h|h
  · rw [A.same h,h,map_zero,zero_add];rfl
  rw [A.same h,h,map_one]
  exact (by decide : ∀ a b : Par, a ≠ b → b = 1+a) _ _ ne

#print axioms Graph.parity
end Torus.TwentyFour
