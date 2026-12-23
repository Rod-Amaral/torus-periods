import TorusFiveHeavyScale

/-! Extracting compatible partial graphs. -/
namespace Torus.PrimeBudget
open Finset
open scoped Classical
variable {p a k j h m n c D z : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

theorem spread (hm : 0<m) (hk : 2<k) (c : HasCap m (p^n) k) :
    ∃ f : Fin k → Point, Cap m (p^n) f ∧ ∃ i j, ¬ (p:ℤ) ∣ (f j).2-(f i).2 := by
  induction n with
  | zero =>
    rw [pow_zero] at c
    have d := le_tau hm c
    rw [one_column hm] at d
    omega
  | succ n ih =>
    obtain ⟨f,cap⟩ := c
    by_cases h : ∃ i j, ¬ (p:ℤ) ∣ (f j).2-(f i).2
    · exact ⟨f,cap,h⟩
    push Not at h
    let g (i : Fin k) : Point := ((f i).1,(f i).2/(p:ℤ))
    have sm : Cap m (p^n) g := by
      intro i j l ij il jl L
      obtain ⟨r,s,x,y,rx,ry,sx,sy⟩ := L
      apply cap _ _ _ ij il jl
      have move {v : Fin k} {z : ℤ} (e : (g v).2-(g i).2 ≡ z*y [ZMOD (p^n:ℕ)]) :
          (f v).2-(f i).2 ≡ z*((p:ℤ)*y) [ZMOD (p^(n+1):ℕ)] := by
        have eq : (f v).2-(f i).2=(p:ℤ)*((g v).2-(g i).2) := by
          have := h i v
          dsimp only [g]
          have a := Int.emod_add_mul_ediv (f v).2 (p:ℤ)
          have b := Int.emod_add_mul_ediv (f i).2 (p:ℤ)
          rw [mul_sub]
          have q : (f i).2%(p:ℤ)=(f v).2%(p:ℤ) := Int.modEq_iff_dvd.mpr this
          omega
        rw [eq,mul_left_comm,pow_succ',Nat.cast_mul]
        exact e.mul_left' (c:=(p:ℤ))
      exact ⟨r,s,x,(p:ℤ)*y,rx,move ry,sx,move sy⟩
    obtain ⟨v,e,d⟩ := ih ⟨g,sm⟩
    refine ⟨v,?_,d⟩
    intro i j l ij il jl L
    obtain ⟨r,s,x,y,rx,ry,sx,sy⟩ := L
    have dv : (↑(p^n:ℕ):ℤ) ∣ (↑(p^(n+1):ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))
    exact e _ _ _ ij il jl ⟨r,s,x,y,rx,ry.of_dvd dv,sx,sy.of_dvd dv⟩


theorem unique_leaf (hp : p.Prime) (ha : 0<a) (cap : Cap (p^a) n f)
    (mixed : ∃ i j, ¬ (p:ℤ) ∣ (f j).2-(f i).2)
    (x : share p (fun i => (f i).1) a S) (y : share p (fun i => (f i).2) a S) :
    S.card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  by_contra ne
  obtain ⟨w,nw⟩ : ∃ w, ¬ (p:ℤ) ∣ (f w).2-(f u).2 := by
    by_contra! no
    obtain ⟨i,j,ji⟩ := mixed
    apply ji
    simpa using dvd_sub (no j) (no i)
  have ws : w∉S := fun h => nw ((dvd_pow_self _ ha.ne').trans (y u hu w h))
  have all := capacity cap {v,w} (u:=u) (by simp [ne,show u≠w from fun e => ws (e ▸ hu)])
  rw [sum_insert (by simp [show v≠w from fun e => ws (e ▸ hv)]),sum_singleton,
    lower (j:=0) (B:=f w) hp ha (by simp) (by simp) (by simpa using nw),pow_zero] at all
  have hit : long p a (f u) (f v) = p^a := by
    unfold long Shear.hits
    have meet (t : Fin (p^a)) : (f v).1-(f u).1 ≡ (t.val:ℤ)*((f v).2-(f u).2) [ZMOD (p^a:ℕ)] := by
      rw [Int.modEq_iff_dvd,Nat.cast_pow]
      exact dvd_sub (dvd_mul_of_dvd_right (y u hu v hv) _) (x u hu v hv)
    simp only [meet,↓reduceIte]
    simp
  omega


#print axioms unique_leaf
end Torus.PrimeBudget
