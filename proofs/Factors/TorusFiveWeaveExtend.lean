import TorusFiveGrowth
import TorusFiveWeaveJoin
namespace Torus.Pencil.Pad
open Torus.Digits Torus.Tree
variable {p a b k x y z : ℕ} [Fact p.Prime]
variable (C : Head p) (w : ℕ→ℤ)

omit [Fact p.Prime] in
theorem low_block {a b : ℕ} (ha : 2 ≤ a) (hb : 4 ≤ b) {A B C' : Point}
    {i j k : Fin (p^2)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ax : A.1 ≡ i.val [ZMOD (p:ℤ)^2]) (ay : A.2 ≡ C.code i [ZMOD (p:ℤ)^4])
    (bx : B.1 ≡ j.val [ZMOD (p:ℤ)^2]) (by' : B.2 ≡ C.code j [ZMOD (p:ℤ)^4])
    (cx : C'.1 ≡ k.val [ZMOD (p:ℤ)^2]) (cy : C'.2 ≡ C.code k [ZMOD (p:ℤ)^4]) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^b) A B C' := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have h1 := pow_dvd_pow (p:ℤ) ha
  have h2 := pow_dvd_pow (p:ℤ) hb
  exact C.distinct ij ik jk ⟨X,Y,Z,W,(hx.of_dvd h1).trans (bx.sub ax),
    (hy.of_dvd h2).trans (by'.sub ay),(hz.of_dvd h1).trans (cx.sub ax),
    (hw.of_dvd h2).trans (cy.sub ay),e⟩

theorem extend (tail:Feasible p a (b+1) w) (ab:a≤b+1)
    (hx : x < p^(a+2)) (hy : y < p^(a+2)) (hz : z < p^(a+2))
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Digits.Flat ((p:ℤ)^(a+2)) ((p:ℤ)^(5+b)) (pt C w x) (pt C w y) (pt C w z) := by
  intro h
  by_cases xy : x%(p^2) = y%(p^2)
  · by_cases xz : x%(p^2) = z%(p^2)
    · have lt (u : ℕ) (hu : u < p^(a+2)) : u/(p^2) < p^a :=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Tree.prime p).pos)).mpr (by rw [pow_add] at hu; exact hu)
      have ne {u v : ℕ} (hm : u%(p^2) = v%(p^2)) (hn : u ≠ v) : u/(p^2) ≠ v/(p^2) := by
        intro eq
        apply hn
        have h := Nat.mod_add_div u (p^2)
        rw [hm,eq,Nat.mod_add_div] at h
        exact h.symm
      apply tail.plain (lt _ hx) (lt _ hy) (lt _ hz) (ne xy nxy) (ne xz nxz)
        (ne (xy.symm.trans xz) nyz)
      rw [pow_add, mul_comm ((p:ℤ)^a),pow_add] at h
      exact shrink (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (prime p).ne_zero)) (pow_ne_zero 5 (Int.natCast_ne_zero.mpr (prime p).ne_zero)) h
        (by rw [← Int.natCast_pow]; exact diff_digit xy.symm) (pull C w xy.symm) (by rw [← Int.natCast_pow]; exact diff_digit xz.symm) (pull C w xz.symm)
    exact adjacent C w tail.lip ab hx hy nxy xy xz h
  by_cases xz : x%(p^2) = z%(p^2)
  · exact adjacent C w tail.lip ab hx hz nxz xz xy h.swap
  by_cases yz : y%(p^2) = z%(p^2)
  · exact adjacent C w tail.lip ab hy hz nyz yz (Ne.symm xy) h.rotate
  exact low_block C (a:=a+2) (b:=5+b) (i:=digit p x) (j:=digit p y) (k:=digit p z)
    (by omega) (by omega)
    (fun q => xy (congrArg Fin.val q)) (fun q => xz (congrArg Fin.val q))
    (fun q => yz (congrArg Fin.val q)) (first_x C w x) (first_y C w x)
    (first_x C w y) (first_y C w y) (first_x C w z) (first_y C w z) h


theorem prepend (h : Feasible p a (b+1) w) (ab : a ≤ b+1) :
    Feasible p (a+2) (5+b+1) (pack C w) := by
  refine ⟨packed C w h.lip,?_⟩
  intro i hi j hj k hk ij ik jk line
  apply extend C w h ab hi hj hk ij ik jk
  obtain ⟨r,s,t,u,rx,ry,sx,sy⟩ := line
  simp only [Int.natCast_pow] at rx ry sx sy
  have flat : Digits.Flat ((p:ℤ)^(a+2)) ((p:ℤ)^(5+b+1))
      (Tree.pt p (pack C w) i) (Tree.pt p (pack C w) j) (Tree.pt p (pack C w) k) :=
    ⟨r*t,r*u,s*t,s*u,rx.symm,ry.symm,sx.symm,sy.symm,by ring⟩
  rw [pow_succ' _ (5+b),← one_mul ((p:ℤ)^(a+2))] at flat
  apply shrink one_ne_zero (Int.natCast_ne_zero.mpr (prime p).ne_zero) flat <;>
    simp [pt,Tree.pt,mul_sub]

#print axioms prepend
end Torus.Pencil.Pad
