import SpqrBridgeDocs.Render
import SpqrBridgeDocs.Contents

def main (args : List String) : IO UInt32 :=
  SpqrBridgeDocs.renderManual (%doc SpqrBridgeDocs.Contents) args
