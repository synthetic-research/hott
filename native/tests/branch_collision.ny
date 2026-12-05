{` Candidate proof for Narya's outer inductive equality.
   Place beside bookhott.ny in the fibrancy repository.
   Not executed in Narya in this session. `}
import "outer_fragment"

def branch_collision (B C : Type) (R : B → C → Type)
  (g : C → B)
  (h : (b : B) (c : C) → R b c → eq B (g c) b)
  (b b' : B) (c : C) (r : R b c) (r' : R b' c)
  : eq B b b'
  ≔ eq.cat B b (g c) b'
      (eq.inv B (g c) b (h b c r)) (h b' c r')
