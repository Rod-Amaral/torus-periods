import TorusFiveBinaryBranch

/-! A recursive upper bound for rectangular binary tori. -/
namespace Torus.BinaryBudget
open Finset
variable {k a h m n : ℕ}

theorem mixed (hm : 0<m) (hk : 2<k) (c : HasCap m (2^n) k) :
    ∃ f : Fin k → Point, Cap m (2^n) f ∧ ∃ i j, ¬ (2:ℤ) ∣ (f j).2-(f i).2 := by
  induction n with
  | zero =>
    rw [pow_zero] at c
    have d := le_tau hm c
    rw [one_column hm] at d
    omega
  | succ n ih =>
    obtain ⟨f,cap⟩ := c
    by_cases h : ∃ i j, ¬ (2:ℤ) ∣ (f j).2-(f i).2
    · exact ⟨f,cap,h⟩
    push Not at h
    let g (i : Fin k) : Point := ((f i).1,(f i).2/2)
    have sm : Cap m (2^n) g := by
      intro i j l ij il jl L
      obtain ⟨r,s,x,y,rx,ry,sx,sy⟩ := L
      apply cap _ _ _ ij il jl
      have move {v : Fin k} {z : ℤ} (e : (g v).2-(g i).2 ≡ z*y [ZMOD (2^n:ℕ)]) :
          (f v).2-(f i).2 ≡ z*(2*y) [ZMOD (2^(n+1):ℕ)] := by
        have eq : (f v).2-(f i).2=2*((g v).2-(g i).2) := by
          have := h i v
          dsimp only [g];omega
        rw [eq,mul_left_comm,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
        exact e.mul_left' (c:=2)
      exact ⟨r,s,x,2*y,rx,move ry,sx,move sy⟩
    obtain ⟨v,p,d⟩ := ih ⟨g,sm⟩
    refine ⟨v,?_,d⟩
    intro i j l ij il jl L
    obtain ⟨r,s,x,y,rx,ry,sx,sy⟩ := L
    have dv : (↑(2^n:ℕ):ℤ) ∣ (↑(2^(n+1):ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))
    exact p _ _ _ ij il jl ⟨r,s,x,y,rx,ry.of_dvd dv,sx,sy.of_dvd dv⟩

theorem bound (ha : 0<a) (c : HasCap (2^a) (2^(a+h)) k) (big : 3*2^a<2*k) :
    price a ((k+1)/2) ≤ h*(2^a-2^(a-1))+2^(a-1) := by
  have two : 2≤2^a := Nat.one_lt_pow ha.ne' (by decide)
  have hk : 2<k := by omega
  obtain ⟨f,cap,u,v,ne⟩ := mixed (by positivity) hk c
  obtain ⟨S,_,many,same,apart⟩ := half (S:=univ) (g:=fun i => (f i).2) (j:=0)
    (by simpa using show 0<k by omega) (by intro i _ j _;simp)
  let R := univ \ S
  have op : opposite f S R := by
    intro i hi j hj
    simpa using apart i hi j (mem_univ _) (mem_sdiff.mp hj).2
  have missing : u∈R ∨ v∈R := by
    by_contra! h
    simp [R] at h
    exact ne (by simpa using same u h.1 v h.2)
  have rp : 0<R.card := card_pos.mpr (missing.elim (fun h => ⟨u,h⟩) (fun h => ⟨v,h⟩))
  obtain ⟨w,hw⟩ := card_pos.mp rp
  have sm := (load cap ha (R:=S) (u:=w) (fun i hi e => op i hi w hw (by simpa using dvd_neg.mpr e))).2
  have tot : R.card+S.card=k := by
    simpa [R] using card_sdiff_add_card_eq_card (subset_univ S)
  simp only [card_univ,Fintype.card_fin] at many
  have low := estimate cap ha rp (show 0<S.card by omega) op (by omega)
  have step' := monotone (n:=(k+1)/2) (m:=S.card) a (by omega) (by omega)
  omega

theorem ceiling (ha : 0<a) (half : 3*2^a≤2*k)
    (over : h*(2^a-2^(a-1))+2^(a-1) < price a ((k+2)/2)) :
    tau (2^a) (2^(a+h)) ≤ k := by
  by_contra! large
  let m := tau (2^a) (2^(a+h))
  change k<m at large
  have cap : HasCap (2^a) (2^(a+h)) m := tau_spec (by positivity) (by positivity)
  have up := bound ha cap (by omega)
  have dn := monotone (n:=(k+2)/2) (m:=(m+1)/2) a (by omega) (by omega)
  omega

theorem rect16 : tau 16 64 ≤ 24 := ceiling (a:=4) (h:=2) (by decide) (by decide) (by decide)
theorem rect32 : tau 32 256 ≤ 48 := ceiling (a:=5) (h:=3) (by decide) (by decide) (by decide)

#print axioms bound
#print axioms ceiling
#print axioms rect16
#print axioms rect32
end Torus.BinaryBudget
